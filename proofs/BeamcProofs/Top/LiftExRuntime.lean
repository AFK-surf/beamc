import BeamcProofs.Top.LiftExCaught
import BeamcProofs.Top.LiftPrimDispatchSites
import BeamcProofs.Sim.BeamToSsa.LiftIndirectSites

/-! Exceptions/try lift side, `raw_raise` (161) (Front C). The lifter reads X0-X2 straight from its
register bindings, resolves the exception edge, appends one `RawRaise` primitive that binds a fresh
value and names X0 with it. With an invalid class the primitive returns `badarg`, an ordinary X0
write (`LocalStepSite.indirectWrite`); with a valid class it raises (`raw_raise_*_target`). -/

namespace BeamcProofs.Top.LiftExRuntime

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Top.LiftReadPrefix (ImmediatesLinked ArgInRange ReadDone)
open BeamcProofs.Top.LiftB0Badmatch
open BeamcProofs.Top.LiftExRaise
open BeamcProofs.Top.LiftExCaught
open scoped BeamcProofs.Sim.BeamToSsa.LiftF0Rows

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

variable {World : Type}

/-- **A successful `raw_raise` (161) dispatch**: the X0-X2 bindings, the resolved edge, one fresh
value, one `RawRaise` row on the open block, and X0 renamed to the fresh value. -/
theorem raw_raise_parts {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr}
    (found : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.runtimeRaiseOpcode true)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ (args : alloc.vec.Vec ssa.ValId) (edge : Option ssa.BlockId)
      (ready allocated emitted : FnLift) (dst : ssa.ValId) (dsts : alloc.vec.Vec ssa.ValId),
      ssa.lift.collect_call_args (alloc.vec.Vec.deref state.regs) 3#u32 = ok (.Ok args) ∧
      FnLift.exc_edge state input index = ok (.Ok edge, ready) ∧
      FnLift.new_val ready .Term = ok (dst, allocated) ∧
      dsts.val = [dst] ∧
      FnLift.emit allocated (.Prim dsts .RawRaise args edge) = ok emitted ∧
      after.regs.val = emitted.regs.val.set 0 (some dst) ∧ after = { emitted with regs := after.regs } := by
  have skipZero := LiftLiteral.runtime_raise_dispatch_skip found opcode run
  have parts := LiftLiteral.runtime_raise_dispatch_emission found opcode run
  simp only [ite_true] at parts
  obtain ⟨args, edge, ready, dst, emitted, collected, resolved, primitive, _, regsEq, shape⟩ := parts
  refine ⟨skipZero, ?_⟩
  have scan : ssa.lift.collect_call_args (alloc.vec.Vec.deref state.regs) 3#u32 = ok (.Ok args) := by
    unfold FnLift.x_args at collected
    obtain ⟨r, scanned, collected⟩ := (bind_eq_ok _ _ _).mp collected
    cases r with
    | Ok value =>
      have same : value = args := by
        first
          | simpa [core.result.Result.map_err] using collected
          | exact (by simpa [core.result.Result.map_err] using collected : args = value).symm
      rw [← same]; exact scanned
    | Err e =>
      simp only [core.result.Result.map_err] at collected
      first
        | (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp collected
           cases (Prod.mk.inj (Result.ok_injective h)).1)
        | (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp collected
           cases Result.ok_injective h)
        | simp at collected
  unfold FnLift.prim1 at primitive
  obtain ⟨⟨d, allocated⟩, fresh, primitive⟩ := (bind_eq_ok _ _ _).mp primitive
  obtain ⟨si, made, primitive⟩ := (bind_eq_ok _ _ _).mp primitive
  obtain ⟨emitted', emitRun, primitive⟩ := (bind_eq_ok _ _ _).mp primitive
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective primitive)
  unfold ssa.lift.result_primitive at made
  obtain ⟨dsts, pushed, made⟩ := (bind_eq_ok _ _ _).mp made
  obtain rfl := Result.ok_injective made
  have dstsVal : dsts.val = [d] := by
    have := BeamcProofs.Ssa.push_ok _ _ _ pushed
    simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using this
  exact ⟨args, edge, ready, allocated, _, _, dsts, scan, resolved, fresh, dstsVal, emitRun, regsEq, shape⟩

theorem none_lt : ssa.verify.NONE.val < 2 ^ 32 := by scalar_tac

/-- An occupied lifter handler stack names an active source handler on an uncaught frame. -/
theorem handlers_of_occupied {ctx : Frontend.Context} {state : FnLift} {s t : Frame}
    (agree : FrameHandlersAgree ctx state s t) (uncaught : s.caught = none)
    (occupied : state.hstack.val ≠ []) : ∃ handler outer, s.handlers = handler :: outer := by
  obtain ⟨rows, _, _⟩ := agree
  rw [uncaught] at rows
  simp only [Option.map_none, Option.toList_none, List.nil_append] at rows
  cases handlers : s.handlers with
  | nil =>
    rw [handlers] at rows
    exact absurd (List.reverse_eq_nil_iff.mp (List.forall₂_nil_left_iff.mp rows)) occupied
  | cons handler outer => exact ⟨handler, outer, rfl⟩

/-- The X0-X2 bindings read the same values on both sides. -/
theorem raw_raise_reads {state : FnLift} {entry : List ssa.ValId} {source target : RegFile}
    {args : alloc.vec.Vec ssa.ValId} {a b c : FullVal}
    (scan : ssa.lift.collect_call_args (alloc.vec.Vec.deref state.regs) 3#u32 = ok (.Ok args))
    (agree : LiftFrame.RegistersAgree state entry source target) (wide : 3 ≤ state.lay.nx.val)
    (ra : source 0 = some a) (rb : source 1 = some b) (rc : source 2 = some c) :
    (args.val.map (CoreToFullSsa.operand entry)).mapM (FullSsa.Operand.read target) = some [a, b, c] := by
  have c3 : UScalar.cast .U32 (3#u64) = 3#u32 := by first | rfl | decide | simp
  have r := LiftReachableFrames.collected_reads (arity := 3#u64) (by rw [c3]; exact scan) agree
    (by decide) (by first | exact wide | simpa using wide)
  rw [r]
  show ((List.range 3).map FullBeam.Src.reg).mapM (FullBeam.Src.read source) = _
  simp [List.range_succ, FullBeam.Src.read, ra, rb, rc]

set_option maxHeartbeats 2400000 in
/-- **`raw_raise` with an invalid class (161)**: the source writes `badarg` to X0; the target runs
the `RawRaise` row (ordinary or caught, the edge untaken) and binds the fresh value to `badarg`;
the next bytecode is placed on the next row position (`LocalStepSite.indirectWrite`). -/
theorem raw_raise_bad_class_site {runtime : Runtime World} {folded : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {external : Exports}
    {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (rowsFit : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} {stop : Usize} {classValue reason stacktrace : FullVal}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.runtimeRaiseOpcode true)
    (sourceAt : folded.fetch s.frame.point =
      some (.reference (.exec .rawRaise [.reg 0, .reg 1, .reg 2] [0])))
    (readClass : s.frame.regs 0 = some classValue) (readReason : s.frame.regs 1 = some reason)
    (readTrace : s.frame.regs 2 = some stacktrace)
    (invalid : ∀ cls, classValue ≠ .atom (Beam.classAtom cls))
    (uncaught : s.frame.caught = none) (wide : 3 ≤ site.state.lay.nx.val)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (caughtKind : ∀ {skip : Usize} {after : FnLift},
      FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after) →
      LiftHopGeneric.CaughtKindAt site after) :
    LocalStepSite runtime folded program s t site := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨skipZero, args, edge, ready, allocated, emitted, dst, dsts, scan, edgeRun, fresh, dstsVal, emitRun,
    regsEq, afterShape⟩ := raw_raise_parts code opcode dispatch
  have stateFits : site.state.blocks.val.length < 2 ^ 32 := by
    have bound : ssa.verify.NONE.val < 2 ^ 32 := none_lt
    by_contra large
    have last : site.lifted.emitted.blocks.val.length < site.state.blocks.val.length := by omega
    obtain ⟨_, beyond, _⟩ := (site.lifted.emitsIn_retained site.emission).1 _ _ (List.getElem?_eq_getElem last)
    exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp beyond).1
  obtain ⟨readyShape, _, _, rowsKept, protection, typesGrow⟩ :=
    LiftReachableFrames.exception_edge_fields edgeRun stateFits
  have allocatedShape := LiftRegisters.value_allocation_shape fresh
  obtain ⟨emittedShape, emittedBlocks⟩ := LiftLiteral.emit_fields emitRun
  have readyCur : ready.cur = some site.current := by rw [readyShape]; exact site.active
  have allocatedCur : allocated.cur = some site.current := by rw [allocatedShape]; exact readyCur
  rw [allocatedCur] at emittedBlocks
  obtain ⟨row', instrs, found, updated, appended⟩ := emittedBlocks
  have aBlocks : allocated.blocks = ready.blocks := by rw [allocatedShape]
  rw [aBlocks, rowsKept _ _ site.prefixAt] at found
  obtain rfl := Option.some.inj found
  have inside := (List.getElem?_eq_some_iff.mp (rowsKept _ _ site.prefixAt)).1
  have fBlocks : after.blocks = emitted.blocks := by rw [afterShape]
  have nextAt : after.blocks.val[site.current.val]? = some { site.prefixRow with instrs } := by
    rw [fBlocks, updated, aBlocks]; simp [inside]
  have afterCur : after.cur = some site.current := by
    rw [afterShape, emittedShape]; exact allocatedCur
  have afterLay : after.lay = site.state.lay := by
    rw [afterShape, emittedShape, allocatedShape, readyShape]
  have afterStack : after.hstack = site.state.hstack := by
    rw [afterShape, emittedShape, allocatedShape, readyShape]
  have emittedRegs : emitted.regs = site.state.regs := by
    rw [emittedShape, allocatedShape, readyShape]
  have written : after.regs.val =
      site.state.regs.val.set ((LiftFrame.Register.x 0#u32).liftSlot site.state) (some dst) := by
    rw [regsEq, emittedRegs]; rfl
  -- the successor emission
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨keptTypes, _⟩ := site.lifted.emitsIn_kept emission
  obtain ⟨final, atFinal, _, finalPrefix⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have primOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length + 0]? =
      some (.Prim dsts .RawRaise args edge) := by
    obtain ⟨rest, whole⟩ := finalPrefix
    rw [← whole]
    show (instrs.val ++ rest)[site.prefixRow.instrs.val.length + 0]? = _
    rw [appended]; simp
  -- the fresh value
  have readyTypes : ready.val_types.val.length < 2 ^ 32 := by
    have afterTypes : after.val_types = allocated.val_types := by rw [afterShape, emittedShape]
    have : ready.val_types.val <+: site.fn.val_types.val := by
      rw [site.lifted.types]
      refine List.IsPrefix.trans ?_ keptTypes
      rw [afterTypes, LiftB0Tuple.new_val_types fresh]
      exact List.prefix_append _ _
    exact site.lifted.values_fit this
  have dVal := (LiftReadPrefix.new_val_shape fresh readyTypes).2.2
  have freshId : site.state.val_types.val.length ≤ dst.val := by
    rw [dVal]; exact typesGrow.length_le
  -- both sides read X0-X2
  have reads := raw_raise_reads scan site.registers wide readClass readReason readTrace
  -- the target row: ordinary or caught
  obtain ⟨body, fetched, shape⟩ : ∃ body : LiftSsaExt.Block,
      program.fetch t.frame.point = some body ∧
      (LiftSsaExt.PrimitiveBlock (.reference .rawRaise)
          (args.val.map (CoreToFullSsa.operand site.entry.params.val))
          [CoreToFullSsa.slot site.entry.params.val dst] none body ∨
        ∃ target, body = .caughtPrimitive (.reference .rawRaise)
          (args.val.map (CoreToFullSsa.operand site.entry.params.val))
          [CoreToFullSsa.slot site.entry.params.val dst] target) := by
    cases edge with
    | none =>
      have lowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val
          (.Prim dsts .RawRaise args none) (CoreToFullSsa.programLink core funIndex) =
          some (.prim ⟨.rawRaise, args.val.map (CoreToFullSsa.operand site.entry.params.val),
            dsts.val.map (CoreToFullSsa.slot site.entry.params.val), none⟩) := by
        simp [CoreToFullSsa.instr, CoreToFullSsa.prim] <;> rfl
      obtain ⟨body, translated, bodyAt⟩ := site.fetch_data_instruction projected
        (LiftSsaExt.module_function_at_of_callee unique site.linked) rowsFit primOriginal rfl
      rw [LiftSsaExt.Program.lower_reference lowered rfl] at translated
      obtain rfl := (Option.some.inj translated).symm
      refine ⟨_, by simpa using bodyAt, .inl ?_⟩
      rw [dstsVal]
      exact .reference _ _ _ _
    | some target =>
      have occupied : site.state.hstack.val ≠ [] := fun empty => by
        cases protection.mpr empty
      obtain ⟨handler, outer, active⟩ := handlers_of_occupied site.handlers uncaught occupied
      obtain ⟨edge', body, rowEdge, lowered, bodyAt⟩ := fetch_prim_edge site projected
        (LiftSsaExt.module_function_at_of_callee unique site.linked) rowsFit primOriginal
      have longer : site.prefixRow.instrs.val.length + 0 < ({ site.prefixRow with instrs } : ssa.SsaBlock).instrs.val.length := by
        show _ < instrs.val.length
        rw [appended]; simp
      obtain ⟨handlerTarget, landing, landingAt, noParams, targetIs, _⟩ :=
        caughtKind dispatch handler outer active _ _ _ _ _ rowEdge ⟨_, nextAt, longer⟩
      have caught : body = .caughtPrimitive (.reference .rawRaise)
          (args.val.map (CoreToFullSsa.operand site.entry.params.val))
          (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) handlerTarget := by
        cases program with
        | reference old =>
          exact absurd (handler_extended projected site.lifted.installed
            (LiftSsaExt.module_function_at_of_callee unique site.linked) targetIs) id
        | extended =>
          have rows := LiftSsaExt.runtime_raise_instruction (names := .ofProgram core)
            (entry := site.entry.params.val) (link := CoreToFullSsa.programLink core funIndex)
            (args := args) (dsts := dsts) true landingAt noParams targetIs
          simp only [ite_true] at rows
          rw [LiftSsaExt.Program.lowerInstr, rows] at lowered
          exact (Option.some.inj lowered).symm
      refine ⟨body, by simpa using bodyAt, .inr ⟨handlerTarget, ?_⟩⟩
      rw [caught, dstsVal]; rfl
  have write := LiftIndirectSites.raw_raise_write (runtime := runtime) sourceAt fetched shape readClass readReason readTrace
    reads invalid
  -- the successor placement
  have sourcePc : site.context.offsets[next.val]? = some (s.frame.point.pc + 1) := by
    rw [width, skipZero]; simpa using offset
  have targetPc : t.advance.frame.point = { t.frame.point with pc := t.frame.point.pc +
      ({ site.prefixRow with instrs }.instrs.val.length - site.prefixRow.instrs.val.length) } := by
    have len : ({ site.prefixRow with instrs } : ssa.SsaBlock).instrs.val.length =
        site.prefixRow.instrs.val.length + 1 := by
      show instrs.val.length = _
      rw [appended, List.length_append, List.length_singleton]
    rw [len]
    show ({ t.frame.point with pc := t.frame.point.pc + 1 } : Point) = _
    simp only [Point.mk.injEq, true_and]
    omega
  have successor := LiftPrimDispatchSites.FramePlacement.prim_write_successor site (ReadDone.start site)
    stopAt within dispatch width afterCur nextAt sourcePc targetPc
    (dst := .x 0#u32) (id := dst) (value := .atom atomBadarg)
    (lt_of_lt_of_le (show (0#u32).val < 3 by simp) wide) ⟨.inl (show (0#u32).val < 1024 by simp), by simp⟩
    afterLay written afterStack
    freshId site.handlers
  exact .indirectWrite write successor

/-- A failing `rawRaise` fails the same way in any module and process. -/
theorem raw_raise_eval_any {runtime : Runtime World} {m : Nat} {p : Process World}
    {classValue reason stacktrace : FullVal} {exc : Exception}
    (raised : Spec.Prim.rawRaise.eval runtime m p [classValue, reason, stacktrace] = .failed exc p []) :
    ∀ (m' : Nat) (p' : Process World),
      Spec.Prim.rawRaise.eval runtime m' p' [classValue, reason, stacktrace] = .failed exc p' [] := by
  intro m' p'
  cases classValue with
  | atom id =>
    change (match (if id = Beam.classAtom .error then some ExcClass.error
        else if id = Beam.classAtom .exit then some .exit
        else if id = Beam.classAtom .throw then some .throw else none) with
      | some cls => PrimOutcome.failed ⟨cls, reason, (unpackStacktrace stacktrace).2⟩ p []
      | none => PrimOutcome.values [.atom atomBadarg] p []) = _ at raised
    change (match (if id = Beam.classAtom .error then some ExcClass.error
        else if id = Beam.classAtom .exit then some .exit
        else if id = Beam.classAtom .throw then some .throw else none) with
      | some cls => PrimOutcome.failed ⟨cls, reason, (unpackStacktrace stacktrace).2⟩ p' []
      | none => PrimOutcome.values [.atom atomBadarg] p' []) = _
    generalize (if id = Beam.classAtom .error then some ExcClass.error
        else if id = Beam.classAtom .exit then some .exit
        else if id = Beam.classAtom .throw then some .throw else none) = found at raised ⊢
    cases found with
    | none => cases raised
    | some cls => cases raised; rfl
  | _ => cases raised

set_option maxHeartbeats 2400000 in
/-- **`raw_raise` with a valid class (161)**: the target runs the `RawRaise` row, which fails with
the source's exception: from an ordinary row on a handler-free frame (`RaiseTarget.saved`), or
from a caught row whose handler has the source handler's kind (`RaiseTarget.current`). -/
theorem raw_raise_target {runtime : Runtime World}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {external : Exports}
    {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (rowsFit : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} {stop : Usize} {classValue reason stacktrace : FullVal} {exc : Exception}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.runtimeRaiseOpcode true)
    (readClass : s.frame.regs 0 = some classValue) (readReason : s.frame.regs 1 = some reason)
    (readTrace : s.frame.regs 2 = some stacktrace)
    (raised : Spec.Prim.rawRaise.eval runtime s.currentModule s.process [classValue, reason, stacktrace] =
      .failed exc s.process [])
    (uncaught : s.frame.caught = none) (wide : 3 ≤ site.state.lay.nx.val)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (caughtKind : ∀ {skip : Usize} {after : FnLift},
      FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after) →
      LiftHopGeneric.CaughtKindAt site after) :
    LiftBranchTrace.RaiseTarget runtime program s t exc ∧
      ∀ handler outer, s.frame.handlers = handler :: outer → CaughtRaise runtime program site exc handler := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨skipZero, args, edge, ready, allocated, emitted, dst, dsts, scan, edgeRun, fresh, dstsVal, emitRun,
    regsEq, afterShape⟩ := raw_raise_parts code opcode dispatch
  have stateFits : site.state.blocks.val.length < 2 ^ 32 := by
    have bound : ssa.verify.NONE.val < 2 ^ 32 := none_lt
    by_contra large
    have last : site.lifted.emitted.blocks.val.length < site.state.blocks.val.length := by omega
    obtain ⟨_, beyond, _⟩ := (site.lifted.emitsIn_retained site.emission).1 _ _ (List.getElem?_eq_getElem last)
    exact Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp beyond).1
  obtain ⟨readyShape, _, _, rowsKept, protection, _⟩ :=
    LiftReachableFrames.exception_edge_fields edgeRun stateFits
  have allocatedShape := LiftRegisters.value_allocation_shape fresh
  obtain ⟨emittedShape, emittedBlocks⟩ := LiftLiteral.emit_fields emitRun
  have readyCur : ready.cur = some site.current := by rw [readyShape]; exact site.active
  have allocatedCur : allocated.cur = some site.current := by rw [allocatedShape]; exact readyCur
  rw [allocatedCur] at emittedBlocks
  obtain ⟨row', instrs, found, updated, appended⟩ := emittedBlocks
  have aBlocks : allocated.blocks = ready.blocks := by rw [allocatedShape]
  rw [aBlocks, rowsKept _ _ site.prefixAt] at found
  obtain rfl := Option.some.inj found
  have inside := (List.getElem?_eq_some_iff.mp (rowsKept _ _ site.prefixAt)).1
  have fBlocks : after.blocks = emitted.blocks := by rw [afterShape]
  have nextAt : after.blocks.val[site.current.val]? = some { site.prefixRow with instrs } := by
    rw [fBlocks, updated, aBlocks]; simp [inside]
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨final, atFinal, _, finalPrefix⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have primOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length + 0]? =
      some (.Prim dsts .RawRaise args edge) := by
    obtain ⟨rest, whole⟩ := finalPrefix
    rw [← whole]
    show (instrs.val ++ rest)[site.prefixRow.instrs.val.length + 0]? = _
    rw [appended]; simp
  have reads := raw_raise_reads scan site.registers wide readClass readReason readTrace
  have targetFails := raw_raise_eval_any raised t.currentModule t.process
  cases edge with
  | none =>
    have clear : s.frame.handlers = [] := by
      have empty := protection.mp rfl
      obtain ⟨rows, _, _⟩ := site.handlers
      rw [uncaught, empty] at rows
      simpa using rows
    have lowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val
        (.Prim dsts .RawRaise args none) (CoreToFullSsa.programLink core funIndex) =
        some (.prim ⟨.rawRaise, args.val.map (CoreToFullSsa.operand site.entry.params.val),
          dsts.val.map (CoreToFullSsa.slot site.entry.params.val), none⟩) := by
      simp [CoreToFullSsa.instr, CoreToFullSsa.prim] <;> rfl
    obtain ⟨body, translated, bodyAt⟩ := site.fetch_data_instruction projected
      (LiftSsaExt.module_function_at_of_callee unique site.linked) rowsFit primOriginal rfl
    rw [LiftSsaExt.Program.lower_reference lowered rfl] at translated
    obtain rfl := (Option.some.inj translated).symm
    refine ⟨.saved (LiftBranchTrace.Prefix.refl runtime program t) clear site.handlers.2.1
      (.primitive (by simpa using bodyAt) (.reference _ _ _ _) reads targetFails), fun _ _ active => ?_⟩
    rw [clear] at active
    cases active
  | some target =>
    have occupied : site.state.hstack.val ≠ [] := fun empty => by
      cases protection.mpr empty
    obtain ⟨handler, outer, active⟩ := handlers_of_occupied site.handlers uncaught occupied
    obtain ⟨edge', body, rowEdge, lowered, bodyAt⟩ := fetch_prim_edge site projected
      (LiftSsaExt.module_function_at_of_callee unique site.linked) rowsFit primOriginal
    have longer : site.prefixRow.instrs.val.length + 0 <
        ({ site.prefixRow with instrs } : ssa.SsaBlock).instrs.val.length := by
      show _ < instrs.val.length
      rw [appended]; simp
    obtain ⟨handlerTarget, landing, landingAt, noParams, targetIs, kindEq⟩ :=
      caughtKind dispatch handler outer active _ _ _ _ _ rowEdge ⟨_, nextAt, longer⟩
    have caught : body = .caughtPrimitive (.reference .rawRaise)
        (args.val.map (CoreToFullSsa.operand site.entry.params.val))
        (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) handlerTarget := by
      cases program with
      | reference old =>
        exact absurd (handler_extended projected site.lifted.installed
          (LiftSsaExt.module_function_at_of_callee unique site.linked) targetIs) id
      | extended =>
        have rows := LiftSsaExt.runtime_raise_instruction (names := .ofProgram core)
          (entry := site.entry.params.val) (link := CoreToFullSsa.programLink core funIndex)
          (args := args) (dsts := dsts) true landingAt noParams targetIs
        simp only [ite_true] at rows
        rw [LiftSsaExt.Program.lowerInstr, rows] at lowered
        exact (Option.some.inj lowered).symm
    subst caught
    have instruction : LiftBranchTrace.RaiseInstruction runtime program t exc (some handlerTarget) :=
      .caught (op := .reference .rawRaise) (by simpa using bodyAt) reads targetFails
    refine ⟨.current (LiftBranchTrace.Prefix.refl runtime program t) active site.handlers.2.1 instruction kindEq,
      fun handler' outer' active' => ?_⟩
    rw [active] at active'
    obtain ⟨rfl, rfl⟩ := List.cons.inj active'
    have readyLen : emitted.blocks.val.length = ready.blocks.val.length := by
      rw [updated, aBlocks, List.length_set]
    have afterCur : after.cur = some site.current := by
      rw [afterShape]; show emitted.cur = _; rw [emittedShape]; exact allocatedCur
    refine ⟨t, [], handlerTarget, site.state, ready, after, 0#usize, target, edge', 0, dsts, args, .RawRaise,
      LiftBranchTrace.Prefix.refl runtime program t, instruction, kindEq, rfl, rfl, rfl, rfl, rfl, le_refl _,
      (List.getElem?_eq_some_iff.mp site.prefixAt).1, edgeRun, skipZero ▸ dispatch,
      by rw [fBlocks, readyLen], fun j other => ?_, .inr afterCur, primOriginal, rowEdge, targetIs,
      by rw [site.targetPc], rfl, rfl, stateFits, List.prefix_refl _, ?_, fun _ _ => rfl⟩
    · rw [fBlocks, updated, aBlocks, List.getElem?_set_ne (Ne.symm other)]
    · have e : after.val_types = allocated.val_types := by
        first
          | rw [afterShape, emittedShape]
          | (rw [afterShape]; show emitted.val_types = _; rw [emittedShape])
      rw [e, LiftB0Tuple.new_val_types fresh]
      exact List.prefix_append _ _

set_option maxHeartbeats 2400000 in
/-- **`build_stacktrace` (160)**: the source rewrites X0 with the trace unpacked from it; the
target runs the `BuildStacktrace` row on X0's binding. The lifter clears the X bindings and names
X0 with the fresh value, so the next bytecode is placed on the next row position with only X0 and
the Y bindings live (`LocalStepSite.fallibleValues`). -/
theorem build_stacktrace_site {runtime : Runtime World} {folded : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {external : Exports}
    {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (rowsFit : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (agree : StatesAgree core program s t)
    {ins : beam.BeamInstr} {stop : Usize} {raw : FullVal}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 160#u16)
    (sourceAt : folded.fetch s.frame.point = some (.reference (.exec .buildStacktrace [.reg 0] [0])))
    (readRaw : s.frame.regs 0 = some raw) (wide : 3 ≤ site.state.lay.nx.val)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    LocalStepSite runtime folded program s t site := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨skipZero, value, dst, emitted, cleared, regRead, prim, clobbered, regsEq, afterShape, _⟩ :=
    LiftLiteral.build_stacktrace_dispatch_parts code opcode dispatch
  have bound := LiftReadPrefix.reg_val_binding regRead
  unfold FnLift.prim1 at prim
  obtain ⟨⟨d, allocated⟩, fresh, prim⟩ := (bind_eq_ok _ _ _).mp prim
  obtain ⟨si, made, prim⟩ := (bind_eq_ok _ _ _).mp prim
  obtain ⟨emitted', emitRun, prim⟩ := (bind_eq_ok _ _ _).mp prim
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective prim)
  unfold ssa.lift.result_primitive at made
  obtain ⟨dsts, pushed, made⟩ := (bind_eq_ok _ _ _).mp made
  obtain rfl := Result.ok_injective made
  have dstsVal : dsts.val = [d] := by
    have := BeamcProofs.Ssa.push_ok _ _ _ pushed
    simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using this
  have allocatedShape := LiftRegisters.value_allocation_shape fresh
  obtain ⟨emittedShape, emittedBlocks⟩ := LiftLiteral.emit_fields emitRun
  have allocatedCur : allocated.cur = some site.current := by rw [allocatedShape]; exact site.active
  rw [allocatedCur] at emittedBlocks
  obtain ⟨row', instrs, found, updated, appended⟩ := emittedBlocks
  have aBlocks : allocated.blocks = site.state.blocks := by rw [allocatedShape]
  rw [aBlocks, site.prefixAt] at found
  obtain rfl := Option.some.inj found
  have inside := (List.getElem?_eq_some_iff.mp site.prefixAt).1
  obtain ⟨clearedShape, clearedWidth, high, low⟩ := LiftFrame.clobber_x_fields clobbered
  have emittedRegs : emitted'.regs = site.state.regs := by rw [emittedShape, allocatedShape]
  have emittedLay : emitted'.lay = site.state.lay := by rw [emittedShape, allocatedShape]
  have fBlocks : after.blocks = emitted'.blocks := by rw [afterShape, clearedShape]
  have nextAt : after.blocks.val[site.current.val]? = some { site.prefixRow with instrs } := by
    rw [fBlocks, updated, aBlocks]; simp [inside]
  have afterCur : after.cur = some site.current := by
    rw [afterShape, clearedShape, emittedShape]; exact allocatedCur
  have afterLay : after.lay = site.state.lay := by rw [afterShape, clearedShape]; exact emittedLay
  have afterStack : after.hstack = site.state.hstack := by
    rw [afterShape, clearedShape, emittedShape, allocatedShape]
  rw [emittedRegs, emittedLay] at high
  rw [emittedLay] at low
  rw [emittedRegs] at clearedWidth
  -- the successor emission
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨keptTypes, _⟩ := site.lifted.emitsIn_kept emission
  have kept : ({ site.prefixRow with instrs } : ssa.SsaBlock).instrs.val <+: site.original.instrs.val := by
    obtain ⟨final, atFinal, _, body⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
    obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
    exact body
  have primOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length + 0]? =
      some (.Prim dsts .BuildStacktrace (LiftLiteral.oneValue value) none) := by
    obtain ⟨rest, whole⟩ := kept
    rw [← whole]
    show (instrs.val ++ rest)[site.prefixRow.instrs.val.length + 0]? = _
    rw [appended]; simp
  -- the fresh value
  have stateTypes : site.state.val_types.val.length < 2 ^ 32 := by
    have afterTypes : after.val_types = allocated.val_types := by rw [afterShape, clearedShape, emittedShape]
    have : site.state.val_types.val <+: site.fn.val_types.val := by
      rw [site.lifted.types]
      refine List.IsPrefix.trans ?_ keptTypes
      rw [afterTypes, LiftB0Tuple.new_val_types fresh]
      exact List.prefix_append _ _
    exact site.lifted.values_fit this
  have dVal := (LiftReadPrefix.new_val_shape fresh stateTypes).2.2
  -- the target row
  have oneVal : (LiftLiteral.oneValue value).val = [value] := by
    first
      | rfl
      | (simp [LiftLiteral.oneValue, alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make]; rfl)
  have lowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val
      (.Prim dsts .BuildStacktrace (LiftLiteral.oneValue value) none) (CoreToFullSsa.programLink core funIndex) =
      some (.prim ⟨.buildStacktrace, (LiftLiteral.oneValue value).val.map (CoreToFullSsa.operand site.entry.params.val),
        dsts.val.map (CoreToFullSsa.slot site.entry.params.val), none⟩) := by
    simp [CoreToFullSsa.instr, CoreToFullSsa.prim] <;> rfl
  obtain ⟨body, translated, bodyAt⟩ := site.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) rowsFit primOriginal rfl
  rw [LiftSsaExt.Program.lower_reference lowered rfl] at translated
  obtain rfl := (Option.some.inj translated).symm
  rw [oneVal, dstsVal] at bodyAt
  have operandRead : (CoreToFullSsa.operand site.entry.params.val value).read t.frame.regs = some raw := by
    show t.frame.regs (CoreToFullSsa.slot site.entry.params.val value) = some raw
    rw [← site.registers.x_agree 0 (by omega) value bound]
    exact readRaw
  let trace := (unpackStacktrace raw).2
  let dslot := CoreToFullSsa.slot site.entry.params.val d
  have successor : FrameSite core (s.advance.withRegs (s.frame.regs.write 0 trace)).frame
      (t.advance.withRegs (t.frame.regs.write dslot trace)).frame := by
    refine ⟨{ site with
      bytecode := next
      state := after
      offset := site.offset + 1
      prefixRow := { site.prefixRow with instrs }
      sourcePc := ?_
      sourceMod := site.sourceMod
      emission := emission
      active := afterCur
      prefixAt := nextAt
      instructionPrefix := kept
      offsetEq := ?_
      targetPc := ?_
      registers := ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      registerWidth := ?_
      handlers := ?_ }⟩
    · rw [width, skipZero]; simpa [State.advance, State.atPc, State.withRegs] using offset
    · rw [site.offsetEq]
      show _ = instrs.val.length + _
      rw [appended]
      simp only [List.length_append, List.length_singleton]
      omega
    · simp [State.advance, State.atPc, State.withRegs, site.targetPc, Nat.add_assoc]
    · intro i within id named
      rw [afterLay] at within
      rw [regsEq] at named
      by_cases zero : i = 0
      · subst i
        rw [List.getElem?_set_self (by omega)] at named
        obtain rfl := Option.some.inj (Option.some.inj named)
        simp [RegFile.write, State.withRegs, State.advance, dslot]
      · rw [List.getElem?_set_ne (Ne.symm zero), low i within] at named
        cases Option.some.inj named
    · intro i within id named
      rw [afterLay] at within named
      rw [regsEq, List.getElem?_set_ne (by omega), high _ (by omega)] at named
      have fresh' : CoreToFullSsa.slot site.entry.params.val id ≠ dslot := by
        intro same
        have equal := CoreToFullSsa.slot_injective _ same
        have below := site.lifted.emitsIn_names site.emission _ id named
        rw [equal] at below
        simp only [LiftEmissionGrowth.count] at below
        omega
      simp only [State.withRegs, State.advance, RegFile.write,
        ite_eq_right (show 0 ≠ 1024 + i by omega), ite_eq_right (Ne.symm fresh')]
      exact site.registers.y_agree i within id named
    · intro i within id named
      rw [afterLay] at within
      rw [regsEq] at named
      by_cases zero : i = 0
      · subst i
        simp [RegFile.write, State.withRegs, State.advance]
      · rw [List.getElem?_set_ne (Ne.symm zero), low i within] at named
        cases Option.some.inj named
    · intro i within id named
      rw [afterLay] at within named
      rw [regsEq, List.getElem?_set_ne (by omega), high _ (by omega)] at named
      simp only [State.withRegs, State.advance, RegFile.write, ite_eq_right (show 0 ≠ 1024 + i by omega)]
      exact site.registers.y_defined i within id named
    · intro i within id named
      rw [afterLay] at within named
      rw [regsEq, List.getElem?_set_ne (by omega), high _ (by omega)] at named
      have fresh' : CoreToFullSsa.slot site.entry.params.val id ≠ dslot := by
        intro same
        have equal := CoreToFullSsa.slot_injective _ same
        have below := site.lifted.emitsIn_names site.emission _ id named
        rw [equal] at below
        simp only [LiftEmissionGrowth.count] at below
        omega
      simp only [State.withRegs, State.advance, RegFile.write,
        ite_eq_right (show 0 ≠ 2049 + i by omega), ite_eq_right (Ne.symm fresh')]
      exact site.registers.f_agree i within id named
    · intro i within id named
      rw [afterLay] at within named
      rw [regsEq, List.getElem?_set_ne (by omega), high _ (by omega)] at named
      simp only [State.withRegs, State.advance, RegFile.write, ite_eq_right (show 0 ≠ 2049 + i by omega)]
      exact site.registers.f_defined i within id named
    · unfold LiftFrame.RegistersSized
      rw [afterLay, regsEq, List.length_set, clearedWidth]
      exact site.registerWidth
    · unfold FrameHandlersAgree
      rw [afterStack]
      exact site.handlers
  have process : { s.process with reds := 0 } = { t.process with reds := 0 } := agree.process
  exact .fallibleValues (args := [raw]) (results := [trace]) sourceAt (by simp [FullBeam.Src.read, readRaw])
    rfl rfl (LiftBranchTrace.Prefix.refl runtime program t) (by simpa using bodyAt) (.inl ⟨_, .reference _ _ _ _⟩)
    (by simp [operandRead]) rfl rfl process (by simp [FullSsa.bindResults, dslot]) successor

end BeamcProofs.Top.LiftExRuntime
