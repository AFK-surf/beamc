import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftB0MapPut
import BeamcProofs.Top.LiftB0Tuple
import BeamcProofs.Top.LiftB0Badmatch
import BeamcProofs.Top.LiftExCaught
import BeamcProofs.Top.ExcEdgeLanding

/-! # The `put_map_assoc` (154) / `put_map_exact` (155) site (maps put, Front C)

A placed `put_map_assoc|exact Fail Map Dst Live [K1 V1 … Kn Vn]` with the fail operand `{f,0}` on a
handler-free frame is one step of the lift hop, chosen by the outcome of the update (the same
`Prim.putMapAssoc|Exact` on both sides):

* the update returns the new map: `LocalStepSite.fallibleValues`. The target runs the silent
  operand prefix (the map, then the keys and values), then the primitive, whose fresh value the
  lifter binds to the destination (`prim_write_successor`);
* it fails (`badmap`, or `badkey` for an exact update of a missing key): the source raises
  (`RaiseSource.primitive`) and so does the target's primitive, which has no exception edge on a
  handler-free frame (`RaiseTarget.saved`).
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
open private mapM_some_length mapM_some_getElem from BeamcProofs.Top.LiftReadPrefix

variable {World : Type}

/-- The put primitive of an opcode. -/
def putPrim (exact : Bool) : Prim := if exact then .putMapExact else .putMapAssoc

open private mapPutMany mapPut mapGet evalIndependent from BeamcProofs.Spec.FullPrim in
/-- **A map update evaluates the same everywhere**: on an even change list it either returns one map
or fails with one exception, the process unchanged and no event. -/
theorem putMap_eval (runtime : Runtime World) (exact : Bool) (x : FullVal) (changes : List FullVal)
    (even : changes.length % 2 = 0) :
    (∃ v : FullVal, ∀ (c : Nat) (p : Process World),
      Prim.eval runtime c p (putPrim exact) (x :: changes) = .values [v] p) ∨
    (∃ exc : Exception, ∀ (c : Nat) (p : Process World),
      Prim.eval runtime c p (putPrim exact) (x :: changes) = .failed exc p) := by
  have many : ∀ (rest : List FullVal), rest.length % 2 = 0 → ∀ entries,
      (∃ v : FullVal, ∀ p : Process World, mapPutMany exact p entries rest = .values [v] p) ∨
      (∃ exc : Exception, ∀ p : Process World, mapPutMany exact p entries rest = .failed exc p) := by
    intro rest
    induction rest using List.twoStepInduction with
    | nil => intro _ entries; exact .inl ⟨.map entries, fun p => by simp [mapPutMany]⟩
    | singleton a => intro odd; simp at odd
    | cons_cons k v rest ih =>
      intro even entries
      simp only [List.length_cons] at even
      have evenRest : rest.length % 2 = 0 := by omega
      by_cases missing : (exact && (mapGet entries k).isNone) = true
      · exact .inr ⟨_, fun p => by simp only [mapPutMany, missing, ite_true]; rfl⟩
      · rcases ih evenRest (mapPut entries k v) with ⟨w, hw⟩ | ⟨e, he⟩
        · exact .inl ⟨w, fun p => by simp only [mapPutMany, missing, Bool.false_eq_true, ite_false]; exact hw p⟩
        · exact .inr ⟨e, fun p => by simp only [mapPutMany, missing, Bool.false_eq_true, ite_false]; exact he p⟩
  cases x
  case map entries =>
    rcases many changes even entries with ⟨w, hw⟩ | ⟨e, he⟩
    · exact .inl ⟨w, fun c p => by cases exact <;> simp [putPrim, Prim.eval, evalIndependent, hw]⟩
    · exact .inr ⟨e, fun c p => by cases exact <;> simp [putPrim, Prim.eval, evalIndependent, he]⟩
  all_goals exact .inr ⟨_, fun c p => by cases exact <;> simp [putPrim, Prim.eval, evalIndependent] <;> rfl⟩

/-- `map_put_instr` appends one primitive row naming the fresh result. -/
theorem map_put_row {d : ssa.ValId} {ops : alloc.vec.Vec ssa.ValId} {fail : Option ssa.BlockId} {exact : Bool}
    {row : ssa.SsaInstr} (run : ssa.lift.map_put_instr d ops fail exact = ok row) :
    ∃ dsts : alloc.vec.Vec ssa.ValId, dsts.val = [d] ∧
      row = .Prim dsts (if exact then .MapPutExact else .MapPutAssoc) ops fail := by
  unfold ssa.lift.map_put_instr at run
  cases exact <;> simp only [bind_ok, Bool.false_eq_true, ite_false, ite_true] at run <;>
  · unfold ssa.lift.result_primitive at run
    obtain ⟨dsts, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    have := BeamcProofs.Ssa.push_ok _ _ _ pushed
    refine ⟨dsts, by simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using this, ?_⟩
    exact (Result.ok_injective run).symm

set_option maxHeartbeats 2000000 in
/-- **The `put_map_assoc|exact` site on a handler-free frame** (fail operand `{f,0}`): a
`fallibleValues` step when the update returns, a `raiseSite` when it fails. -/
theorem putMap_site_free {runtime : Runtime World} {folded : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {external : Exports}
    {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (rowsFit : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (agree : StatesAgree core program s t)
    {ins : beam.BeamInstr} {exact : Bool} {mapArg live : beam.BeamArg} {changes : alloc.vec.Vec beam.BeamArg}
    {dst : Register} {srcMap : FullBeam.Src} {changeSrcs : List FullBeam.Src} {mapX : FullVal}
    {changeXs : List FullVal} {stop : Usize}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = if exact then 155#u16 else 154#u16)
    (operands : ins.args.val = [.Label 0#u32, mapArg, dst.operand, live, .List changes])
    (sourceAt : folded.fetch s.frame.point =
      some (.reference (.exec (putPrim exact) (srcMap :: changeSrcs) [dst.beamSlot] none)))
    (mapDecoded : site.context.src mapArg = some srcMap) (mapValue : srcMap.read s.frame.regs = some mapX)
    (changesDecoded : changes.val.mapM site.context.src = some changeSrcs)
    (changeValues : changeSrcs.mapM (FullBeam.Src.read s.frame.regs) = some changeXs)
    (even : changes.val.length % 2 = 0)
    (mapRange : ArgInRange site.state mapArg) (changesRange : ∀ a ∈ changes.val, ArgInRange site.state a)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (dstRange : dst.inRange site.state) (dstSmall : LiftB0Frame.Small dst)
    (xNarrow : site.state.lay.nx.val ≤ 1024)
    (clear : s.frame.handlers = []) (uncaught : s.frame.caught = none)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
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
  obtain rfl := argAt _ (.Label 0#u32) _ (by rw [operands]; rfl) failAt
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
  -- no handler: no exception edge
  have emptyStack : listState.hstack.val = [] := by
    rw [preStack]
    obtain ⟨rows, _, _⟩ := site.handlers
    rw [clear, uncaught] at rows
    simp only [Option.map_none, Option.toList_none, List.nil_append, List.forall₂_nil_left_iff,
      List.reverse_eq_nil_iff] at rows
    exact rows
  rw [show (Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize) = ok (.Label 0#u32) from by
    exact LiftB0Tuple.index_usize_of_getElem _ _ _ (by rw [LiftB0Tuple.deref_val, operands]; rfl)] at failAt
  have failEq : FnLift.fail_edge listState site.lifted.input (.Label 0#u32) site.bytecode =
      FnLift.exc_edge listState site.lifted.input site.bytecode := by
    unfold FnLift.fail_edge; rfl
  rw [failEq, LiftB0Badmatch.exc_edge_empty emptyStack] at failRun
  obtain ⟨failNone, rfl⟩ := Prod.mk.inj (Result.ok_injective failRun)
  obtain rfl := (Aeneas.Std.core.result.Result.Ok.inj failNone).symm
  have flagEq : decide ((if exact then 155#u16 else 154#u16) = beam.opcodes.OP_PUT_MAP_EXACT) = exact := by
    cases exact <;> with_unfolding_all decide
  rw [flagEq] at made
  obtain ⟨dsts, dstsVal, rfl⟩ := map_put_row made
  -- allocation, emission and write shapes
  have allocatedTypes := LiftB0Tuple.new_val_types fresh
  obtain ⟨emittedEq, blocks⟩ := LiftLiteral.emit_fields emitRun
  have allocatedShape := LiftRegisters.value_allocation_shape fresh
  have allocatedCur : allocated.cur = some site.current := by rw [allocatedShape]; exact listActive
  rw [allocatedCur] at blocks
  obtain ⟨original, instrs, found, updated, appendedRow⟩ := blocks
  have allocatedBlocks : allocated.blocks = listState.blocks := by rw [allocatedShape]
  rw [allocatedBlocks, listRowAt] at found
  obtain rfl := Option.some.inj found
  have emittedRegs : emitted.regs = site.state.regs := by rw [emittedEq, allocatedShape]; exact preRegs
  have emittedLay : emitted.lay = site.state.lay := by rw [emittedEq, allocatedShape]; exact preLay
  have dstRangeE : dst.inRange emitted := by
    cases dst <;> simpa only [LiftFrame.Register.inRange, emittedLay] using dstRange
  have sizedE : RegistersSized emitted := by
    obtain ⟨exact', small⟩ := site.registerWidth
    exact ⟨by rw [emittedRegs, emittedLay]; exact exact', by rw [emittedRegs]; exact small⟩
  obtain ⟨afterShape, written⟩ := LiftF0Sites.write_register dstRangeE sizedE write
  have afterTypes : after.val_types.val = listState.val_types.val ++ [.Term] := by
    rw [afterShape]; show emitted.val_types.val = _; rw [emittedEq]; exact allocatedTypes
  have afterLits : after.new_lits = listState.new_lits := by
    rw [afterShape]; show emitted.new_lits = _; rw [emittedEq, allocatedShape]
  have afterCur : after.cur = some site.current := by
    rw [afterShape]; show emitted.cur = _; rw [emittedEq]; exact allocatedCur
  have afterLay : after.lay = site.state.lay := by rw [afterShape]; exact emittedLay
  have afterStack : after.hstack = site.state.hstack := by
    rw [afterShape]; show emitted.hstack = _; rw [emittedEq, allocatedShape]; exact preStack
  have inside := (List.getElem?_eq_some_iff.mp listRowAt).1
  have nextAt : after.blocks.val[site.current.val]? = some { listRow with instrs } := by
    rw [afterShape]; show emitted.blocks.val[_]? = _
    rw [updated]
    simp [allocatedBlocks, inside]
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
  -- the appended primitive row
  have noEdge : ssa.verify.instr_edge (.Prim dsts (if exact then .MapPutExact else .MapPutAssoc) ops none) =
      ok none := by
    cases exact <;> rfl
  have lowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val
      (.Prim dsts (if exact then .MapPutExact else .MapPutAssoc) ops none) (CoreToFullSsa.programLink core) =
      some (.prim ⟨putPrim exact, ops.val.map (CoreToFullSsa.operand site.entry.params.val),
        dsts.val.map (CoreToFullSsa.slot site.entry.params.val), none⟩) := by
    cases exact <;> simp [CoreToFullSsa.instr, CoreToFullSsa.prim, putPrim] <;> rfl
  have bodyAt := LiftB0Tuple.fetch_after_read site projected unique rowsFit stopAt within dispatch nextAt
    done.grows appendedRow noEdge lowered
  rw [← done.point] at bodyAt
  have process : { s.process with reds := 0 } = { ready.process with reds := 0 } := by
    rw [pre.process]; exact agree.process
  have even' : changeXs.length % 2 = 0 := by rw [changeWidth]; exact even
  rcases putMap_eval runtime exact mapX changeXs even' with ⟨v, evaluated⟩ | ⟨exc, evaluated⟩
  · -- the update returns: the destination binds the fresh value
    have dVal : d.val = listState.val_types.val.length := by
      have fits : listState.val_types.val.length < 2 ^ 32 := site.lifted.values_fit typesPrefix
      exact (LiftReadPrefix.new_val_shape fresh fits).2.2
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
      have longer := done.grows.length_le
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
    exact .placed site (.fallibleValues sourceAt sourceRead (evaluated _ _) rfl pre bodyAt (.inl ⟨_, .reference _ _ _ _⟩)
      operandsRead (evaluated _ _) rfl process bound successor)
  · -- the update fails: both sides raise
    have tClear : t.frame.handlers = [] := site.handlers.2.1
    have readyClear : ready.frame.handlers = [] := done.handlersTarget.1.trans tClear
    exact .raiseSite (.primitive sourceAt sourceRead (evaluated _ _))
      (.saved pre clear tClear (.primitive bodyAt (.reference _ _ _ _) operandsRead (evaluated _ _)))
      (fun _ _ active => by rw [clear] at active; cases active)

open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt in
/-- A map update with an exception edge to a handler lowers to the caught primitive. -/
theorem map_put_instruction {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {edge : ssa.BlockId}
    {row : ssa.SsaBlock} {handler : LiftSsaExt.ExceptionTarget} {args dsts : alloc.vec.Vec ssa.ValId}
    (exact : Bool) (found : f.blocks.val[edge.val]? = some row) (empty : row.params.val = [])
    (target : LiftSsaExt.exceptionTarget f base edge = some handler) :
    LiftSsaExt.instr names f base entry (.Prim dsts (if exact then .MapPutExact else .MapPutAssoc) args (some edge)) link =
      some (.caughtPrimitive (.reference (putPrim exact))
        (args.val.map (CoreToFullSsa.operand entry)) (dsts.val.map (CoreToFullSsa.slot entry)) handler) := by
  have next := LiftSsaExt.continuation_some (base := base) found empty
  cases exact <;> simp [LiftSsaExt.instr, CoreToFullSsa.instr, CoreToFullSsa.prim, putPrim,
    primitiveBlock, LiftSsaExt.rawFailure, LiftSsaExt.callEdge, next, target]

end BeamcProofs.Top.LiftB0MapPutSite
