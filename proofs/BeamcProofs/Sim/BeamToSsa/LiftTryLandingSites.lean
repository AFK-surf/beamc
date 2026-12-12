import BeamcProofs.Sim.BeamToSsa.LiftTryLandings
import BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites

/-! `try_case` at a production landing placement (G4 `try`, `landings`).

At a pending `try` landing just past the handler label, the source runs `try_case` and the
target reaches the linked `GetException` reader along its landing path. The placement at the
reader fixes the production dispatch of `try_case`; its successor (`TryCaseSuccessor`, G3b's
generalized `production_try_case_successor`), the linked reader row (`fetch_data_instruction`)
and the fresh reader names give `ContinuingSite.tryLanding`. -/

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Sim.BeamToSsa.LiftTryLandingSites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted
open LiftMixed
open LiftEmissionGrowth (count)

variable {World : Type}

/-- G3b `production_try_case_successor` in its generalized form (Front C rulings 12-11 18:37:
any Y operand, the reader names are fresh and increasing; `FramePlacement.layoutWide`). Taken as
a premise until G3b lands. -/
def TryCaseSuccessor : Prop :=
  ∀ {core : ssa.SsaProgram} {s t : Frame} (site : FramePlacement core s t) {after : FnLift}
    {ins : beam.BeamInstr} {a : beam.BeamArg} {y : U32} {handler : Handler} {exc : Exception} {stop : Usize},
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins → ins.opcode = 106#u16 →
    ins.args.val[0]? = some a → (a = .YReg y ∨ ∃ t, a = .TypedReg y true t) →
    FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok 0#usize, after) →
    site.state.bend.val[site.block.val]? = some stop → site.bytecode < stop →
    s.caught = some (handler, exc) →
    3 ≤ site.state.lay.nx.val ∧
    ∃ (next : Usize) (dsts : alloc.vec.Vec ssa.ValId) (cls reason trace : ssa.ValId)
      (prefixRow : ssa.SsaBlock) (regs : alloc.vec.Vec (Option ssa.ValId)) (clearedSlot : U32),
      clearedSlot.val = site.state.lay.nx.val + y.val ∧
      next.val = site.bytecode.val + 1 ∧ site.lifted.emitsIn site.block next after ∧
      dsts.val = [cls, reason, trace] ∧
      after.blocks.val[site.current.val]? = some prefixRow ∧
      prefixRow.instrs.val = site.prefixRow.instrs.val ++
        [.Prim dsts .GetException (alloc.vec.Vec.new ssa.ValId) none] ∧
      after.regs = ((regs.set 0#usize (some cls)).set 1#usize (some reason)).set 2#usize (some trace) ∧
      (∀ i < site.state.lay.nx.val, regs.val[i]? = some none) ∧
      after.lay = site.state.lay ∧
      regs.val.length = site.state.regs.val.length ∧
      after.regs.val.length = site.state.regs.val.length ∧
      (∀ i, site.state.lay.nx.val ≤ i →
        regs.val[i]? = (site.state.regs.val.set clearedSlot.val none)[i]?) ∧
      (∀ i, 3 ≤ i → site.state.lay.nx.val ≤ i →
        after.regs.val[i]? = (site.state.regs.val.set clearedSlot.val none)[i]?) ∧
      FrameHandlersAgree site.context after { s with caught := none } { t with caught := none } ∧
      after.cur = some site.current ∧
      count site.state ≤ cls.val ∧ cls.val < reason.val ∧ reason.val < trace.val

/-- `try_case` consumes no extra bytecode operands. -/
theorem try_case_skip {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} (atIndex : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 106#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) : skip = 0#usize := by
  have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok ins := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, atIndex]
  unfold FnLift.lift_instr at run
  rw [read, bind_ok, opcode] at run
  change (do
    let (result, next) ← FnLift.lift_exception state input (alloc.vec.Vec.deref ins.args) 106#u16 index
    let flow ← core.result.Result.Insts.CoreOpsTry.branch result
    match flow with
    | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
    | .Break residual =>
      let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Usize (core.convert.FromSame CompileError) residual
      ok (err, next)) = _ at run
  obtain ⟨⟨outcome, next⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases outcome with
  | Err reason =>
    change Std.bind
      (ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err reason))) _ = _ at run
    simp [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok value =>
    cases value
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at run
    rw [bind_ok] at run
    have equal := Prod.mk.inj (Result.ok_injective run)
    exact (core.result.Result.Ok.inj equal.1).symm

/-- The linked reader of a `GetException` row. -/
theorem lowered_get_exception {program : LiftSsaExt.Program} {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {dsts : alloc.vec.Vec ssa.ValId} {link : CoreToFullSsa.Link}
    {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr names f base entry (.Prim dsts .GetException (alloc.vec.Vec.new ssa.ValId) none)
      link = some body) :
    body = .landing .tryHandler (dsts.val.map (CoreToFullSsa.slot entry)) := by
  cases program with
  | reference code =>
    have lowerNone : (LiftSsaExt.Program.reference code).lowerInstr names f base entry
        (.Prim dsts .GetException (alloc.vec.Vec.new ssa.ValId) none) link = none := rfl
    rw [lowerNone] at lowered
    cases lowered
  | extended tables code =>
    have lowerIs : (LiftSsaExt.Program.extended tables code).lowerInstr names f base entry
        (.Prim dsts .GetException (alloc.vec.Vec.new ssa.ValId) none) link =
          some (.landing .tryHandler (dsts.val.map (CoreToFullSsa.slot entry))) := rfl
    exact (Option.some.inj (lowerIs.symm.trans lowered)).symm

private theorem write_ne {regs : RegFile} {slot queried : Nat} {value : FullVal} (ne : slot ≠ queried) :
    regs.write slot value queried = regs queried := by
  simp [RegFile.write, ne]

private theorem write_eq {regs : RegFile} {slot : Nat} {value : FullVal} :
    regs.write slot value slot = some value := by
  simp [RegFile.write]

/-- **`try_case` at a production landing placement.** -/
theorem production_try_landing (successor : TryCaseSuccessor) {runtime : Runtime World}
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {core : ssa.SsaProgram}
    {external : Exports} {s t : State World} {landing : Frame}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (·.id.val)).Nodup)
    (site : FramePlacement core s.frame landing)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} {a : beam.BeamArg} {y : U32}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 106#u16)
    (operand : ins.args.val[0]? = some a) (isY : a = .YReg y ∨ ∃ t, a = .TypedReg y true t)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (path : LandingPrefix program t.frame landing)
    {handler targetHandler : Handler} {exc : Exception} {slot : Nat}
    (sourceCaught : s.frame.caught = some (handler, exc)) (targetCaught : t.frame.caught = some (targetHandler, exc))
    (kind : handler.kind = targetHandler.kind) (slotEq : handler.slot = slot) (tryKind : handler.kind = .tryHandler)
    (sourceAt : source.fetch s.frame.point = some (.reference (.tryCase slot))) :
    ContinuingSite runtime source program core s t := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain rfl := try_case_skip bytecode opcode dispatch
  obtain ⟨wide, next, dsts, cls, reason, trace, prefixRow, regs, cleared, clearedEq, nextEq, emission, dstsEq,
    nextAt, nextBody, afterRegs, xNone, afterLay, regsWidth, afterWidth, yRegs, afterY, handlers, afterCur,
    freshCls, clsReason, reasonTrace⟩ :=
    successor site bytecode opcode operand isY dispatch stopAt within sourceCaught
  have kept : prefixRow.instrs.val <+: site.original.instrs.val := by
    obtain ⟨final, atFinal, _, body⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
    obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
    exact body
  have emitted : site.original.instrs.val[site.prefixRow.instrs.val.length + 0]? =
      some (.Prim dsts .GetException (alloc.vec.Vec.new ssa.ValId) none) := by
    obtain ⟨rest, complete⟩ := kept
    rw [← complete, nextBody]
    simp
  obtain ⟨body, lowered, fetched⟩ := site.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) fits emitted
    (by rw [BeamcProofs.Ssa.instr_edge_eq]; rfl)
  obtain rfl := lowered_get_exception lowered
  let entry := site.entry.params.val
  let values := LiftSsaExt.landingValues runtime .tryHandler exc
  have bound : FullSsa.bindResults landing.regs (dsts.val.map (CoreToFullSsa.slot entry)) values =
      some (((landing.regs.write (CoreToFullSsa.slot entry cls) (.atom (Beam.classAtom exc.cls))).write
        (CoreToFullSsa.slot entry reason) exc.reason).write (CoreToFullSsa.slot entry trace)
          (.rawStacktrace exc.cls exc.stacktrace)) := by
    simp [FullSsa.bindResults, dstsEq, values, LiftSsaExt.landingValues]
  have clsReasonNe : CoreToFullSsa.slot entry cls ≠ CoreToFullSsa.slot entry reason := by
    intro same
    have := CoreToFullSsa.slot_injective _ same
    rw [this] at clsReason
    exact Nat.lt_irrefl _ clsReason
  have clsTraceNe : CoreToFullSsa.slot entry cls ≠ CoreToFullSsa.slot entry trace := by
    intro same
    have := CoreToFullSsa.slot_injective _ same
    rw [this] at clsReason
    omega
  have reasonTraceNe : CoreToFullSsa.slot entry reason ≠ CoreToFullSsa.slot entry trace := by
    intro same
    have := CoreToFullSsa.slot_injective _ same
    rw [this] at reasonTrace
    exact Nat.lt_irrefl _ reasonTrace
  have older (i : Nat) (id : ssa.ValId) (live : site.state.regs.val[i]? = some (some id)) :
      CoreToFullSsa.slot entry id ≠ CoreToFullSsa.slot entry cls ∧
      CoreToFullSsa.slot entry id ≠ CoreToFullSsa.slot entry reason ∧
      CoreToFullSsa.slot entry id ≠ CoreToFullSsa.slot entry trace := by
    have below := site.lifted.emitsIn_names site.emission i id live
    refine ⟨fun same => ?_, fun same => ?_, fun same => ?_⟩ <;>
      have := CoreToFullSsa.slot_injective _ same <;> rw [this] at below <;> omega
  have registers : LiftFrame.RegistersAgree after entry
      (((s.frame.regs.write 0 (.atom (Beam.classAtom exc.cls))).write 1 exc.reason).write 2
        (.rawStacktrace exc.cls exc.stacktrace))
      (((landing.regs.write (CoreToFullSsa.slot entry cls) (.atom (Beam.classAtom exc.cls))).write
        (CoreToFullSsa.slot entry reason) exc.reason).write (CoreToFullSsa.slot entry trace)
          (.rawStacktrace exc.cls exc.stacktrace)) := by
    have sets (i : Nat) : after.regs.val[i]? =
        (((regs.val.set 0 (some cls)).set 1 (some reason)).set 2 (some trace))[i]? := by
      rw [afterRegs]
      simp only [alloc.vec.Vec.set_val_eq]
      rfl
    constructor
    · intro i inside id live
      rw [afterLay] at inside
      rw [sets] at live
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | big
      · simp [List.getElem?_set] at live
        obtain ⟨_, rfl⟩ := live
        simp [RegFile.write, Ne.symm clsTraceNe, Ne.symm clsReasonNe]
      · simp [List.getElem?_set] at live
        obtain ⟨_, rfl⟩ := live
        simp [RegFile.write, Ne.symm reasonTraceNe]
      · simp [List.getElem?_set] at live
        obtain ⟨_, rfl⟩ := live
        simp [RegFile.write]
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega), xNone i inside] at live
        cases live
    · intro i inside id live
      rw [afterLay] at inside live
      rw [afterY _ (by omega) (Nat.le_add_right _ _)] at live
      have liveOld : site.state.regs.val[site.state.lay.nx.val + i]? = some (some id) := by
        by_cases hit : cleared.val = site.state.lay.nx.val + i
        · rw [hit] at live
          simp [List.getElem?_set] at live
        · rwa [List.getElem?_set_ne hit] at live
      obtain ⟨ne₁, ne₂, ne₃⟩ := older _ id liveOld
      have agree := site.registers.2 i inside id liveOld
      simp only [RegFile.write, if_neg (by omega : (2 : Nat) ≠ 1024 + i), if_neg (by omega : (1 : Nat) ≠ 1024 + i),
        if_neg (by omega : (0 : Nat) ≠ 1024 + i), if_neg (Ne.symm ne₁), if_neg (Ne.symm ne₂),
        if_neg (Ne.symm ne₃)]
      exact agree
  have fetchedAt : program.fetch landing.point =
      some (.landing .tryHandler (dsts.val.map (CoreToFullSsa.slot entry))) := by
    simpa using fetched
  exact .tryLanding path sourceCaught targetCaught kind slotEq tryKind sourceAt fetchedAt bound ⟨{
    fn := site.fn
    lifted := site.lifted
    context := site.context
    block := site.block
    bytecode := next
    state := after
    base := site.base
    offset := site.offset + 1
    current := site.current
    dense := site.dense
    original := site.original
    prefixRow := prefixRow
    row := site.row
    entry := site.entry
    visited := site.visited
    sameModule := site.sameModule
    sourcePc := by rw [nextEq]; exact nextPc
    emission := emission
    active := afterCur
    prefixAt := nextAt
    originalAt := site.originalAt
    reachable := site.reachable
    visitedWidth := site.visitedWidth
    visitedRows := site.visitedRows
    rank := site.rank
    sourceMod := site.sourceMod
    functionMod := site.functionMod
    linked := site.linked
    rowAt := site.rowAt
    entryAt := site.entryAt
    instructionPrefix := kept
    widthLower := site.widthLower
    widthUpper := site.widthUpper
    offsetEq := by
      rw [nextBody, List.length_append, List.length_singleton, site.offsetEq]
      omega
    targetPc := by
      show ({ landing.point with pc := landing.point.pc + 1 } : Point) = _
      rw [site.targetPc]
      rfl
    registers := registers
    registerWidth := by
      obtain ⟨sized, bounded⟩ := site.registerWidth
      refine ⟨?_, ?_⟩
      · rw [afterWidth, afterLay]
        exact sized
      · rw [afterWidth]
        exact bounded
    handlers := handlers }⟩

/-- **`catch_end` at a production landing.** The target's landing path reaches the linked
catch reader; the reader and the trampoline jump resume at a placement of the `catch_end`
bytecode for the caught value (Front C's `PendingLanding.placement`, catch half). -/
theorem production_catch_landing {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {s t : State World} {landing resumed : Frame}
    {dst : Nat} {edge : FullSsa.Edge} {writes : List (Nat × FullVal)}
    {handler targetHandler : Handler} {exc : Exception} {slot : Nat}
    (path : LandingPrefix program t.frame landing)
    (sourceCaught : s.frame.caught = some (handler, exc)) (targetCaught : t.frame.caught = some (targetHandler, exc))
    (kind : handler.kind = targetHandler.kind) (slotEq : handler.slot = slot)
    (catchKind : handler.kind = .catchHandler)
    (sourceAt : source.fetch s.frame.point = some (.reference (.catchEnd slot)))
    (reader : program.fetch landing.point = some (.landing .catchHandler [dst]))
    (jumpAt : program.fetch { landing.point with pc := landing.point.pc + 1 } =
      some (.reference (.control (.condBr (.constant (.bool true)) edge edge))))
    (arguments : ∀ value, LiftSsaExt.landingValues runtime .catchHandler exc = [value] →
      edge.arguments.mapM (fun (slot, operand) =>
        (operand.read (landing.regs.write dst value)).map (slot, ·)) = some writes)
    (tail : ∀ value, LiftSsaExt.landingValues runtime .catchHandler exc = [value] →
      LandingPrefix program
        { landing with
          point := { landing.point with pc := edge.target }
          regs := writes.foldl (fun rs (slot, value) => rs.write slot value) (landing.regs.write dst value)
          caught := none } resumed)
    (resumedClear : resumed.caught = none)
    (placed : ∀ value, LiftSsaExt.landingValues runtime .catchHandler exc = [value] →
      ∃ (site : FramePlacement core { s.frame with regs := s.frame.regs.write 0 value } resumed)
        (ins : beam.BeamInstr) (stop skip : Usize) (after : FnLift),
        site.lifted.input.m.code.val[site.bytecode.val]? = some ins ∧ ins.opcode = 63#u16 ∧
        FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after) ∧
        site.state.bend.val[site.block.val]? = some stop ∧ site.bytecode < stop ∧
        site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    ContinuingSite runtime source program core s t := by
  refine .catchLanding path sourceCaught targetCaught kind slotEq catchKind sourceAt reader jumpAt arguments tail ?_
  intro value single
  obtain ⟨site, ins, stop, skip, after, bytecode, opcode, dispatch, stopAt, within, offset⟩ := placed value single
  have next := production_catch_end_site site bytecode opcode dispatch stopAt within offset sourceCaught
  have clear : ({ resumed with caught := none } : Frame) = resumed := by
    cases resumed
    simp only at resumedClear
    subst resumedClear
    rfl
  rw [clear] at next
  exact next

end BeamcProofs.Sim.BeamToSsa.LiftTryLandingSites
