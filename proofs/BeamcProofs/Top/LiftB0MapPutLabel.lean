import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftB0MapPutSite
import BeamcProofs.Top.LiftB0MapSite

/-! # The `put_map_assoc|exact` site with a fail label (maps put, Front C)

With a fail label `{f,L}`, `L ≠ 0` (`put_map_exact` in a guard), the lifter resolves the label through
a trampoline (`fail_edge`), and the update is an ordinary primitive with a failure continuation, as
`get_map_elements` (L8):
* the update returns: a `fallibleValues` step;
* it fails: a `fallibleJump` to the label (`trampoline_landing`).
-/

namespace BeamcProofs.Top.LiftB0MapPutSite

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa.LiftBranchTrace (Prefix)
open BeamcProofs.Sim.BeamToSsa.LiftFrame (RegistersAgree RegistersSized Register)
open BeamcProofs.Top.LiftReadPrefix
open BeamcProofs.Top.LiftB0MapPut
open BeamcProofs.Top.LiftHopGeneric
open scoped BeamcProofs.Sim.BeamToSsa.LiftSelectEdges
open private mapM_some_length mapM_some_getElem from BeamcProofs.Top.LiftReadPrefix

variable {World : Type}

/-! ### The edge `effect_of` lists -/

/-- `fail_arg` lists a non-zero fail label as an edge. -/
theorem fail_arg_edges {self : FnLift} {e e' : BeamcCore.Lift.ssa.lift.Eff} {label : U32}
    (nonzero : label ≠ 0#u32) (run : FnLift.fail_arg self e (.Label label) = ok e') :
    label ∈ e'.edges.val := by
  unfold FnLift.fail_arg at run
  dsimp only at run
  split at run
  · exact absurd rfl nonzero
  · obtain ⟨v, push, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    change label ∈ v.val
    rw [BeamcProofs.Ssa.push_ok _ _ _ push]
    exact List.mem_append_right _ (List.mem_singleton_self _)

theorem loop53_edges {self : FnLift} {e e' : BeamcCore.Lift.ssa.lift.Eff} {l : Slice beam.BeamArg}
    {k : Usize} (run : FnLift.effect_of_loop53 self e l k = ok e') : e'.edges = e.edges := by
  unfold FnLift.effect_of_loop53 at run
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => x.1.edges = e.edges) (fun y => y.edges = e.edges)
    ?_ ?_ _ _ rfl run
  · rintro ⟨cur, kc⟩ ⟨next, kn⟩ held step
    simp only [FnLift.effect_of_loop53.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨e1, used, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      exact (LiftB0MapSite.use_arg_edges used).trans held
    · cases Result.ok_injective step
  · rintro ⟨cur, kc⟩ y held step
    simp only [FnLift.effect_of_loop53.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      exact held

/-- The `effect_of` of a `put_map_assoc|exact` lists its non-zero fail label. -/
theorem put_map_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (isPut : ins.opcode = 154#u16 ∨ ins.opcode = 155#u16)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of s input j = ok (.Ok e0))
    {label : U32} (nonzero : label ≠ 0#u32) (failArg : ins.args.val[0]? = some (.Label label)) :
    label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases isPut with put | put
  all_goals
    rw [put] at run
    reduce_at run
    obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e1, failed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e2, used, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e3, looped, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e4, defined, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    have same : a0 = .Label label := by
      obtain ⟨inside, a0Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a0At
      have h : ins.args.val[(0#usize).val]? = some a0 := by rw [List.getElem?_eq_getElem inside, a0Val]
      change ins.args.val[0]? = some a0 at h
      rw [h] at failArg
      exact Option.some.inj failArg
    subst same
    rw [LiftB0MapSite.def_arg_edges defined, loop53_edges looped, LiftB0MapSite.use_arg_edges used]
    exact fail_arg_edges nonzero failed

private theorem valId_lt32 (id : ssa.ValId) : id.val < 2 ^ 32 := by scalar_tac

/-- A non-zero fail label resolves through a trampoline. -/
theorem fail_edge_label {st st' : FnLift} {input : LiftInput} {label : U32} {idx : Usize}
    {r : Option ssa.BlockId} (nonzero : label ≠ 0#u32)
    (run : FnLift.fail_edge st input (.Label label) idx = ok (.Ok r, st')) :
    ∃ fb, r = some fb ∧ FnLift.trampoline st input label idx = ok (.Ok fb, st') := by
  unfold FnLift.fail_edge at run
  dsimp only at run
  split at run
  · exact absurd rfl nonzero
  · obtain ⟨⟨res, st1⟩, tramp, run⟩ := (bind_eq_ok _ _ _).mp run
    cases res with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
    | Ok fb =>
      simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨rEq, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨fb, (core.result.Result.Ok.inj rEq).symm, tramp⟩

open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt in
/-- A map update with an ordinary fail target lowers to the reference primitive whose failure
continuation is the target block's PC (`lower_map_get_elements` for the update). -/
theorem lower_map_put {target : LiftSsaExt.Program} {names : CoreToFullSsa.ExtCtx}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {dsts args : alloc.vec.Vec ssa.ValId} {new : U32} {block : ssa.SsaBlock} (exact : Bool)
    (found : f.blocks.val[new.val]? = some block) (empty : block.params.val = [])
    (plain : LiftSsaExt.exceptionTarget f base new = none) :
    target.lowerInstr names f base entry (.Prim dsts (if exact then .MapPutExact else .MapPutAssoc) args (some new))
      link =
      some (.reference (.prim ⟨putPrim exact, args.val.map (CoreToFullSsa.operand entry),
        dsts.val.map (CoreToFullSsa.slot entry), some (CoreToFullSsa.blockPc f base new.val)⟩)) := by
  have next := LiftSsaExt.continuation_some (base := base) found empty
  cases exact <;> cases target <;> simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, CoreToFullSsa.instr,
    CoreToFullSsa.prim, primitiveBlock, LiftSsaExt.rawFailure, LiftSsaExt.callEdge, next, plain, putPrim]

set_option maxHeartbeats 4000000 in
/-- **The `put_map_assoc|exact` site with a fail label** `{f,L}`, `L ≠ 0`: a `fallibleValues` step
when the update returns, a `fallibleJump` to the label (through the lifter's trampoline) when it
fails. -/
theorem putMap_site_label (argsRead : EdgeArgsRead) {runtime : Runtime World} {folded : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {external : Exports}
    {real : RealLift core} {folded' : LiftGuard.SourceProgram}
    (setting : Setting runtime core real program folded') (codeFits : F0CodeFits real)
    {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (rowsFit : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} {exact : Bool} {mapArg live : beam.BeamArg} {changes : alloc.vec.Vec beam.BeamArg}
    {dst : Register} {srcMap : FullBeam.Src} {changeSrcs : List FullBeam.Src} {mapX : FullVal}
    {changeXs : List FullVal} {stop : Usize} {destLabel : U32} {pc : Nat}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = if exact then 155#u16 else 154#u16)
    (nonzero : destLabel ≠ 0#u32)
    (operands : ins.args.val = [.Label destLabel, mapArg, dst.operand, live, .List changes])
    (sourceAt : folded.fetch s.frame.point =
      some (.reference (.exec (putPrim exact) (srcMap :: changeSrcs) [dst.beamSlot] (some pc))))
    (failPc : site.context.pc destLabel.val = some pc)
    (mapDecoded : site.context.src mapArg = some srcMap) (mapValue : srcMap.read s.frame.regs = some mapX)
    (changesDecoded : changes.val.mapM site.context.src = some changeSrcs)
    (changeValues : changeSrcs.mapM (FullBeam.Src.read s.frame.regs) = some changeXs)
    (even : changes.val.length % 2 = 0)
    (mapRange : ArgInRange site.state mapArg) (changesRange : ∀ a ∈ changes.val, ArgInRange site.state a)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (dstRange : dst.inRange site.state) (dstSmall : LiftB0Frame.Small dst)
    (xNarrow : site.state.lay.nx.val ≤ 1024)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (notTry : LabelNotTry site destLabel) -- `LABEL-NOT-TRY` (LIFTHOP_OPEN, switch-gate)
    (process : { s.process with reds := 0 } = { t.process with reds := 0 }) :
    ContinuingSite runtime folded program core s t := by
  have isPut : (if exact then 155#u16 else 154#u16) = 154#u16 ∨ (if exact then 155#u16 else 154#u16) = 155#u16 := by
    cases exact <;> simp
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨skipZero, mor⟩ := put_map_dispatch code opcode isPut dispatch
  obtain ⟨mapArg', changesArg, failArg, dstArg, changes', mapId, d, mapState, listState, failState, allocated,
    emitted, values, ops, fail, instr, mapAt, mapRead, changesAt, listed, listRead, opsVal, failAt, failRun,
    fresh, made, emitRun, dstAt, write⟩ := put_map_stages isPut mor
  have argAt : ∀ (i : Usize) (a b : beam.BeamArg), ins.args.val[i.val]? = some a →
      Slice.index_usize (alloc.vec.Vec.deref ins.args) i = ok b → b = a := by
    intro i a b found run
    obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ run
    simp only [BeamcProofs.Ssa.deref_val] at inside ⊢
    exact Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans found)
  obtain rfl := argAt _ mapArg _ (by rw [operands]; rfl) mapAt
  obtain rfl := argAt _ (.List changes) _ (by rw [operands]; rfl) changesAt
  obtain rfl := argAt _ (.Label destLabel) _ (by rw [operands]; rfl) failAt
  obtain rfl := argAt _ dst.operand _ (by rw [operands]; rfl) dstAt
  rw [LiftB0Tuple.list_of_list] at listed
  obtain rfl := (Result.ok_injective listed).symm
  -- the reads
  have readMono := read_mono mapRead site.active
  have mapActive : mapState.cur = some site.current := readMono.fields.2.2.1.trans site.active
  have listRun := listRead
  simp only [FnLift.read_list] at listRun
  have listMono := read_list_loop_mono _ _ _ _ _ _ _ _ _ _ mapActive listRun
  have listActive : listState.cur = some site.current := listMono.fields.2.2.1.trans mapActive
  obtain ⟨mapRow, mapRowAt, mapGrows⟩ := readMono.row _ site.prefixAt
  obtain ⟨listRow, listRowAt, listGrows⟩ := listMono.row _ mapRowAt
  have preRegs : listState.regs = site.state.regs := listMono.fields.1.trans readMono.fields.1
  have preLay : listState.lay = site.state.lay := listMono.fields.2.1.trans readMono.fields.2.1
  have preStack : listState.hstack = site.state.hstack :=
    listMono.fields.2.2.2.2.1.trans readMono.fields.2.2.2.2.1
  -- the fail label: a trampoline
  obtain ⟨failBlock, rfl, trampRun⟩ := fail_edge_label nonzero failRun
  have flagEq : decide ((if exact then 155#u16 else 154#u16) = beam.opcodes.OP_PUT_MAP_EXACT) = exact := by
    cases exact <;> with_unfolding_all decide
  rw [flagEq] at made
  obtain ⟨dsts, dstsVal, rfl⟩ := map_put_row made
  have listFits : listState.blocks.val.length < 2 ^ 32 := by
    obtain ⟨_, _, emission0⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
    have finalLen := (site.lifted.emitsIn_retained emission0).length_le
    have trampGrow := LiftMixed.trampoline_rows_grow trampRun
    have fitsR := site.lifted.rows
    have none32 : ssa.verify.NONE.val < 2 ^ 32 := by with_unfolding_all decide
    have allocLen : allocated.blocks.val.length = failState.blocks.val.length := by
      rw [LiftRegisters.value_allocation_shape fresh]
    obtain ⟨_, emitBlocks0⟩ := LiftLiteral.emit_fields emitRun
    have emitLen : emitted.blocks.val.length = allocated.blocks.val.length := by
      revert emitBlocks0
      cases allocated.cur with
      | none => intro h; rw [h]
      | some c => rintro ⟨_, _, _, h, _⟩; rw [h, List.length_set]
    have afterLen : after.blocks.val.length = emitted.blocks.val.length := by
      rw [LiftB0MapSite.write_frame write]
    omega
  obtain ⟨dest, id, args, namedPre, numberedPre, present, edgePre, failVal, postShape, trow, postRows, trowParams,
    trowInstrs, trowTerm⟩ := LiftMixed.trampoline_shape trampRun listFits
  have failCur : failState.cur = some site.current := by rw [postShape]; exact listActive
  -- allocation, emission and write shapes
  have allocatedTypes := LiftB0Tuple.new_val_types fresh
  obtain ⟨emittedEq, blocks⟩ := LiftLiteral.emit_fields emitRun
  have allocatedShape := LiftRegisters.value_allocation_shape fresh
  have allocatedCur : allocated.cur = some site.current := by rw [allocatedShape]; exact failCur
  rw [allocatedCur] at blocks
  obtain ⟨original, instrs, found, updated, appendedRow⟩ := blocks
  have allocatedBlocks : allocated.blocks = failState.blocks := by rw [allocatedShape]
  have inside := (List.getElem?_eq_some_iff.mp listRowAt).1
  have failRowAt : failState.blocks.val[site.current.val]? = some listRow := by
    rw [postRows, List.getElem?_append_left inside]; exact listRowAt
  rw [allocatedBlocks, failRowAt] at found
  obtain rfl := Option.some.inj found
  have failRegs : failState.regs = listState.regs := by rw [postShape]
  have failLay : failState.lay = listState.lay := by rw [postShape]
  have failTypes : failState.val_types = listState.val_types := by rw [postShape]
  have failLits : failState.new_lits = listState.new_lits := by rw [postShape]
  have failStack : failState.hstack = listState.hstack := by rw [postShape]
  have emittedRegs : emitted.regs = site.state.regs := by
    rw [emittedEq, allocatedShape]; exact failRegs.trans preRegs
  have emittedLay : emitted.lay = site.state.lay := by
    rw [emittedEq, allocatedShape]; exact failLay.trans preLay
  have dstRangeE : dst.inRange emitted := by
    cases dst <;> simpa only [LiftFrame.Register.inRange, emittedLay] using dstRange
  have sizedE : RegistersSized emitted := by
    obtain ⟨exact', small⟩ := site.registerWidth
    exact ⟨by rw [emittedRegs, emittedLay]; exact exact', by rw [emittedRegs]; exact small⟩
  obtain ⟨afterShape, written⟩ := LiftF0Sites.write_register dstRangeE sizedE write
  have afterTypes : after.val_types.val = listState.val_types.val ++ [.Term] := by
    rw [afterShape]; show emitted.val_types.val = _; rw [emittedEq]; rw [allocatedTypes, failTypes]
  have afterLits : after.new_lits = listState.new_lits := by
    rw [afterShape]; show emitted.new_lits = _; rw [emittedEq, allocatedShape]; exact failLits
  have afterCur : after.cur = some site.current := by
    rw [afterShape]; show emitted.cur = _; rw [emittedEq]; exact allocatedCur
  have afterLay : after.lay = site.state.lay := by rw [afterShape]; exact emittedLay
  have afterStack : after.hstack = site.state.hstack := by
    rw [afterShape]; show emitted.hstack = _; rw [emittedEq, allocatedShape]; exact failStack.trans preStack
  have afterBlocks : after.blocks.val = failState.blocks.val.set site.current.val { listRow with instrs } := by
    rw [afterShape]; show emitted.blocks.val = _
    rw [updated, allocatedBlocks]
  have failInside : site.current.val < failState.blocks.val.length := by
    rw [postRows]; simp; omega
  have nextAt : after.blocks.val[site.current.val]? = some { listRow with instrs } := by
    rw [afterBlocks, List.getElem?_set_self failInside]
  -- the successor emission bounds the read state's types and literals
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨keptTypes, keptLits⟩ := site.lifted.emitsIn_kept emission
  have typesPrefix : listState.val_types.val <+: site.fn.val_types.val := by
    rw [site.lifted.types]
    refine List.IsPrefix.trans ?_ keptTypes
    rw [afterTypes]; exact List.prefix_append _ _
  have litsKept : listState.new_lits.val <+: site.lifted.emitted.new_lits.val := by
    rw [← afterLits]; exact keptLits
  obtain ⟨final, atFinal, _, finalPrefix⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have later : listRow.instrs.val <+: site.original.instrs.val := by
    refine List.IsPrefix.trans ?_ finalPrefix
    show listRow.instrs.val <+: instrs.val
    rw [appendedRow]; exact List.prefix_append _ _
  have primAt : site.original.instrs.val[listRow.instrs.val.length]? =
      some (.Prim dsts (if exact then .MapPutExact else .MapPutAssoc) ops (some failBlock)) := by
    obtain ⟨tail, whole⟩ := finalPrefix
    change instrs.val ++ tail = _ at whole
    rw [← whole, appendedRow, List.append_assoc]
    simp
  -- the operand reads: the map, then the changes
  have valuesFit : site.state.val_types.val.length < 2 ^ 32 := by
    have := (readMono.types.trans (listMono.types.trans typesPrefix)).length_le
    rw [site.lifted.types] at this
    have := site.lifted.fits.1
    omega
  obtain ⟨ready0, events0, run0, done0, mapRead0, grows0⟩ := read_step (runtime := runtime) site projected unique
    rowsFit (ReadDone.start site) mapRead mapDecoded mapValue mapRange linked (listMono.lits.trans litsKept)
    mapRowAt (listGrows.trans later) (types_kept_of_prefix (listMono.types.trans typesPrefix)) site.lifted.fits.2
    valuesFit
  have changeWidth : changeXs.length = changes.val.length := by
    rw [mapM_some_length changeValues, mapM_some_length changesDecoded]
  have sources : ∀ (i : Nat) (arg : beam.BeamArg), (alloc.vec.Vec.deref changes).val[i]? = some arg →
      ∃ src x, site.context.src arg = some src ∧ src.read s.frame.regs = some x ∧ changeXs[i]? = some x := by
    intro i arg argAt
    rw [LiftB0Tuple.deref_val] at argAt
    obtain ⟨src, srcAt, decodedAt⟩ := mapM_some_getElem changesDecoded argAt
    obtain ⟨x, xAt, readAt⟩ := mapM_some_getElem changeValues srcAt
    exact ⟨src, x, decodedAt, readAt, xAt⟩
  obtain ⟨ready, events1, run1, done, listRead1, kept1⟩ := read_list_loop_prefix site projected unique rowsFit
    (alloc.vec.Vec.deref changes) sources (by rw [changeWidth, LiftB0Tuple.deref_val])
    (fun a member => changesRange a (by rwa [LiftB0Tuple.deref_val] at member)) linked listRowAt later
    typesPrefix litsKept _ mapState mapRow ready0
    (alloc.vec.Vec.with_capacity ssa.ValId (Slice.len (alloc.vec.Vec.deref changes))) 0#usize rfl (by simp)
    done0 (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity]) listRun
  have pre := run0.append run1
  have mapReadF : (CoreToFullSsa.operand site.entry.params.val mapId).read ready.frame.regs = some mapX := by
    have keep := kept1 mapId grows0.named
    simp only [CoreToFullSsa.operand, FullSsa.Operand.read] at mapRead0 ⊢
    rw [keep]; exact mapRead0
  have operandsRead : (ops.val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
      (FullSsa.Operand.read ready.frame.regs) = some (mapX :: changeXs) := by
    rw [opsVal, List.map_cons, List.mapM_cons, mapReadF, listRead1]
    rfl
  have sourceRead : (srcMap :: changeSrcs).mapM (FullBeam.Src.read s.frame.regs) = some (mapX :: changeXs) := by
    simp [List.mapM_cons, mapValue, changeValues]
  -- the frame fields the reads keep
  have tablesMap := LiftEmissionEffects.Worker.read _ _ _ _ _ mapRead
  have tablesList := LiftEmissionEffects.Worker.read_list _ _ _ _ _ listRead
  have tablesEq : LiftEmissionEffects.effectTable listState = LiftEmissionEffects.effectTable site.state :=
    tablesList.trans tablesMap
  have labelsMap := LiftBoundsFields.Worker.read _ _ _ _ _ mapRead
  have labelsList := LiftBoundsFields.Worker.read_list _ _ _ _ _ listRead
  have preLabels : listState.label_block = site.state.label_block :=
    congrArg (fun x => x.2.2.1) (labelsList.trans labelsMap)
  have preParams : listState.param_regs = site.state.param_regs := congrArg (fun x => x.2.2.2.2.1) tablesEq
  have preNumbers : listState.ssa_of = site.state.ssa_of := congrArg (fun x => x.2.2.2.2.2.1) tablesEq
  have wide : LiftEmissionGrowth.Names (2 ^ 32) (LiftEmissionGrowth.count site.state) site.state.regs.val := by
    intro _ id _
    have := valId_lt32 id
    omega
  have held : LiftEmissionGrowth.Keeps (2 ^ 32) site.state site.state :=
    ⟨rfl, le_refl _, .refl _, ⟨wide, rfl⟩, rfl, rfl, LiftEmissionGrowth.frozen_refl _, List.prefix_rfl,
      List.prefix_rfl⟩
  have grownMap := LiftEmissionGrowth.Worker.read _ _ _ _ held _ mapRead
  have grownList := LiftEmissionGrowth.Worker.read_list _ _ _ _ grownMap.2.1 _ listRead
  have preRows : site.state.blocks.val.length ≤ listState.blocks.val.length :=
    grownMap.2.2.2.trans grownList.2.2
  -- the trampoline and the label it lands on
  have siteOther : LiftEffectFields.handlerOpcode ins.opcode = false := by
    rw [opcode]; cases exact <;> decide
  have siteBif : LiftBifFields.bifOpcode ins.opcode = false := by
    rw [opcode]; cases exact <;> decide
  have member := placement_module_mem setting site
  have width' := site.bstart_width (codeFits _ member)
  obtain ⟨st0, entered⟩ := placementEntered core site
  have listedFinal := listed_final_of_listed site width' entered stopAt within code siteBif
    (fun _ _ run => put_map_edges code (by rw [opcode]; exact isPut) run nonzero (by rw [operands]; rfl))
  have readKept : ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
      ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
        t.frame.regs (CoreToFullSsa.slot site.entry.params.val a) := by
    intro a small
    have := readMono.types.length_le
    rw [kept1 a (by omega), grows0.kept a small]
  have failNe : site.current.val ≠ failBlock.val := by rw [failVal]; omega
  have postAfter : failState.blocks.val.length ≤ after.blocks.val.length := by
    rw [afterBlocks, List.length_set]
  have closedRow : after.blocks.val[failBlock.val]? = failState.blocks.val[failBlock.val]? := by
    rw [afterBlocks, List.getElem?_set_ne failNe]
  have away : after.cur ≠ some failBlock := by
    rw [afterCur]
    intro same
    exact failNe (congrArg UScalar.val (Option.some.inj same))
  have edgeOf : ssa.verify.instr_edge (.Prim dsts (if exact then .MapPutExact else .MapPutAssoc) ops
      (some failBlock)) = ok (some failBlock) := by cases exact <;> rfl
  have failEdge := site.instr_edge_successor primAt edgeOf
  obtain ⟨pc', dense, landing, count, pcAt, rankDense, ⟨trowE, trowAt, _⟩, reachedT, ⟨rowD, rowDAt, rowDParams⟩,
    plainOf, landingPath, pending⟩ := trampoline_landing argsRead setting codeFits site stopAt within
      code siteOther listedFinal preRegs preParams preNumbers preLabels preRows trampRun dispatch postAfter
      closedRow away failEdge ready.frame.regs readKept
  obtain rfl := Option.some.inj (pcAt.symm.trans failPc)
  -- the primitive at the read point
  have grown := done.grows.length_le
  obtain ⟨ids, updatedI, new, body, step, newAt, newRank, _, lowered, fetched⟩ :=
    site.fetch_edge_instruction projected (LiftSsaExt.module_function_at_of_callee unique site.linked) rowsFit
      (i := listRow.instrs.val.length - site.prefixRow.instrs.val.length)
      (by rw [Nat.add_sub_cancel' grown]; exact primAt) trowAt reachedT
  have updatedEq := LiftMixed.set_instr_edge_prim step (new := new) (by simpa using newAt)
  subst updatedEq
  have newDense : new = dense := UScalar.eq_of_val_eq (by rw [newRank, rankDense])
  subst newDense
  rw [lower_map_put exact rowDAt rowDParams (plainOf notTry)] at lowered
  obtain rfl := Option.some.inj lowered
  have readyAt : program.fetch ready.frame.point = some (.reference (.prim ⟨putPrim exact,
      ops.val.map (CoreToFullSsa.operand site.entry.params.val), dsts.val.map (CoreToFullSsa.slot site.entry.params.val),
      some (CoreToFullSsa.blockPc site.fn site.base new.val)⟩)) := by
    rw [done.point]; exact fetched
  have processReady : { s.process with reds := 0 } = { ready.process with reds := 0 } := by
    rw [process, pre.process]
  have even' : changeXs.length % 2 = 0 := by rw [changeWidth]; exact even
  rcases putMap_eval runtime exact mapX changeXs even' with ⟨v, evaluated⟩ | ⟨exc, evaluated⟩
  · -- the update returns: the destination binds the fresh value
    have dVal : d.val = listState.val_types.val.length := by
      have fits : failState.val_types.val.length < 2 ^ 32 := by
        rw [failTypes]; exact site.lifted.values_fit typesPrefix
      rw [(LiftReadPrefix.new_val_shape fresh fits).2.2, failTypes]
    have liftSame : dst.liftSlot emitted = dst.liftSlot site.state := by
      cases dst <;> simp only [LiftFrame.Register.liftSlot, emittedLay]
    have writtenRead : after.regs.val = listState.regs.val.set (dst.liftSlot site.state) (some d) := by
      rw [written, emittedRegs, liftSame, preRegs]
    have aliasFree : dst.unaliased site.state := by
      cases dst with
      | x i => simp only [LiftFrame.Register.unaliased, LiftB0Frame.Small] at dstSmall ⊢; omega
      | y i => simp only [LiftFrame.Register.unaliased, LiftB0Frame.Small] at dstSmall ⊢; omega
    have sourcePc : site.context.offsets[next.val]? = some (s.frame.point.pc + 1) := by
      rw [width, skipZero]; simpa using offset
    have targetPc : ready.advance.frame.point = { t.frame.point with pc := t.frame.point.pc +
        ({ listRow with instrs }.instrs.val.length - site.prefixRow.instrs.val.length) } := by
      have len : ({ listRow with instrs } : ssa.SsaBlock).instrs.val.length = listRow.instrs.val.length + 1 := by
        show instrs.val.length = _
        rw [appendedRow, List.length_append, List.length_singleton]
      rw [len]
      show ({ ready.frame.point with pc := ready.frame.point.pc + 1 } : Point) = _
      rw [done.point]
      simp only [Point.mk.injEq, true_and]
      omega
    have successor := LiftPrimDispatchSites.FramePlacement.prim_write_successor site done stopAt within dispatch
      width afterCur nextAt sourcePc targetPc dstRange aliasFree afterLay writtenRead afterStack (le_of_eq dVal.symm)
      (LiftB0Tuple.handlers_retarget site.handlers done.handlersTarget.1 done.handlersTarget.2) (value := v)
    have bound : FullSsa.bindResults ready.frame.regs (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) [v] =
        some (ready.frame.regs.write (CoreToFullSsa.slot site.entry.params.val d) v) := by
      rw [dstsVal]; rfl
    exact .placed site (.fallibleValues sourceAt sourceRead (evaluated _ _) rfl pre readyAt
      (.inl ⟨_, .reference _ _ _ _⟩) operandsRead (evaluated _ _) rfl processReady bound successor)
  · -- the update fails: the fail label
    let failPoint : Point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base new.val⟩
    have frameEq : (ready.atPc (CoreToFullSsa.blockPc site.fn site.base new.val)).frame =
        { t.frame with point := failPoint, regs := ready.frame.regs } := by
      have modEq : ready.frame.point.modAtom = site.fn.mod_atom.val := by rw [done.point, site.targetPc]
      obtain ⟨hh, hc⟩ := done.handlersTarget
      simp only [State.atPc]
      revert hh hc modEq
      generalize ready.frame = rf
      intro hh hc modEq
      obtain ⟨⟨m, q⟩, r, h, c⟩ := rf
      simp only at hh hc modEq
      subst hh hc modEq
      rfl
    exact .placed site (.fallibleJump sourceAt sourceRead (evaluated _ _) pre readyAt
      (.reference _ _ _ _) operandsRead (evaluated _ _) rfl processReady (frameEq ▸ landingPath) (.inr pending))

end BeamcProofs.Top.LiftB0MapPutSite
