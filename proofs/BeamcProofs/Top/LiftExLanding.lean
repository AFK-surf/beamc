import BeamcProofs.Top.LiftExTrampoline
import BeamcProofs.Sim.BeamToSsa.LiftTryLandings
import BeamcProofs.Sim.BeamToSsa.LiftCatchLandings
import BeamcProofs.Top.LiftReadPrefix


/-! Exceptions/try lift side, the landing steps (Front C): `try_case` and `catch_end` on a pending
landing (`TRY-CASE-LANDING`, `CATCH-LANDING`). The landing's origin (`LiftExTrampoline`): A raise under an active try handler leaves through the lifter's trampoline for the
handler's label (`FnLift.exc_edge`), which jumps to the label's block; the analysis recorded the
raising stack there (`LiftEdgeProduction.handler_top_entry`, under `TRIM-HANDLER-FREE`). So the
landing reaches the `PendingBlockLabel` at the handler's label with the exception caught on both
sides (`LandingOrigin`). -/

namespace BeamcProofs.Top.LiftExLanding

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed

open private caughtPayload from BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Top.LiftHopGeneric

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- After `try_case`, the lifter's X0–X2 name the three fresh exception values and its Y bank is the
landing's with the try slot cleared; the target binds the three values at their slots. -/
theorem try_case_registers {core : ssa.SsaProgram} [ProgOf core] {s landing : Frame}
    (site : FramePlacement core s landing) {after : FnLift} {ins : beam.BeamInstr} {y : U32}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 106#u16)
    (operand : ins.args.val[0]? = some (.YReg y))
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok 0#usize, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {handler : Handler} {exc : Exception} (caught : s.caught = some (handler, exc))
    (wide : 3 ≤ site.state.lay.nx.val) (a r st : FullVal) :
    ∃ (cls reason trace : ssa.ValId) (dsts : alloc.vec.Vec ssa.ValId),
      dsts.val = [cls, reason, trace] ∧
      site.original.instrs.val[site.prefixRow.instrs.val.length]? =
        some (.Prim dsts .GetException (alloc.vec.Vec.new ssa.ValId) none) ∧
      (∀ row, after.blocks.val[site.current.val]? = some row → row.instrs.val <+: site.original.instrs.val) ∧
      LiftFrame.RegistersAgree after site.entry.params.val (((s.regs.write 0 a).write 1 r).write 2 st)
        (((landing.regs.write (CoreToFullSsa.slot site.entry.params.val cls) a).write
          (CoreToFullSsa.slot site.entry.params.val reason) r).write (CoreToFullSsa.slot site.entry.params.val trace) st) := by
  obtain ⟨next, dsts, cls, reason, trace, prefixRow', regs0, clearedSlot, _, _, emission, dstsEq, finalRow, instrs,
    afterRegs, xNone, afterLay, _, afterLen, _, yAfter, _, _⟩ :=
    production_try_case_successor site bytecode opcode operand dispatch stopAt within caught
  obtain ⟨_, popped, allocated, emitted, clobbered, cls', reason', trace', _, _, poppedRun, _, _, allocatedShape, _,
    emitRun, clobberRun, afterShape, first, second, t1, t2, t3, classRun, reasonRun, traceRun⟩ :=
    LiftFrame.try_case_dispatch_fields bytecode opcode operand dispatch
  -- the register file is at least three wide
  have siteLen : site.state.regs.val.length =
      site.state.lay.nx.val + site.state.lay.ny.val + site.state.lay.nf.val := site.registerWidth.1
  have len3 : 3 ≤ after.regs.val.length := by rw [afterLen, siteLen]; omega
  -- both lemmas name the same three values
  have pick (k : Nat) (hk : k < 3) (a0 a1 a2 : Option ssa.ValId) (base : alloc.vec.Vec (Option ssa.ValId))
      (eq : after.regs = ((base.set 0#usize a0).set 1#usize a1).set 2#usize a2) :
      after.regs.val[k]? = [a0, a1, a2][k]? := by
    have baseLen : base.val.length = after.regs.val.length := by
      rw [eq]; simp [alloc.vec.Vec.set_val_eq]
    have h0 : 0 < base.val.length := by omega
    have h1 : 1 < base.val.length := by omega
    have h2 : 2 < base.val.length := by omega
    rw [eq]
    rcases k with _ | _ | _ | k
    · simp [alloc.vec.Vec.set_val_eq, List.getElem?_set, h0, h1, h2]
    · simp [alloc.vec.Vec.set_val_eq, List.getElem?_set, h0, h1, h2]
    · simp [alloc.vec.Vec.set_val_eq, List.getElem?_set, h0, h1, h2]
    · omega
  have regsShape : after.regs = ((clobbered.regs.set 0#usize (some cls')).set 1#usize (some reason')).set
      2#usize (some trace') := by rw [afterShape]
  have same (k : Nat) (hk : k < 3) := (pick k hk _ _ _ _ afterRegs).symm.trans (pick k hk _ _ _ _ regsShape)
  obtain rfl : cls = cls' := Option.some.inj (Option.some.inj (same 0 (by omega)))
  obtain rfl : reason = reason' := Option.some.inj (Option.some.inj (same 1 (by omega)))
  obtain rfl : trace = trace' := Option.some.inj (Option.some.inj (same 2 (by omega)))
  -- the three values are fresh and increasing
  have poppedTypes : popped.val_types = site.state.val_types := by
    rw [(LiftFrame.apply_hstack_fields poppedRun).1]
  have afterTypes : after.val_types = allocated.val_types := by
    rw [afterShape, (LiftFrame.clobber_x_fields clobberRun).1, (LiftLiteral.emit_fields emitRun).1]
  have kept := (site.lifted.emitsIn_kept emission).1
  rw [afterTypes] at kept
  have fitsAll := site.lifted.values_fit (kept.trans (by rw [site.lifted.types]))
  have firstShape := LiftReadPrefix.new_val_shape classRun (by
    have := LiftStartParams.new_val_shape traceRun
    have := LiftStartParams.new_val_shape reasonRun
    have := LiftStartParams.new_val_shape classRun
    omega)
  have secondShape := LiftReadPrefix.new_val_shape reasonRun (by
    have := LiftStartParams.new_val_shape traceRun
    have := LiftStartParams.new_val_shape reasonRun
    omega)
  have thirdShape := LiftReadPrefix.new_val_shape traceRun (by
    have := LiftStartParams.new_val_shape traceRun
    omega)
  have clsVal : cls.val = site.state.val_types.val.length := by rw [firstShape.2.2, poppedTypes]
  have reasonVal : reason.val = site.state.val_types.val.length + 1 := by
    rw [secondShape.2.2, firstShape.2.1, poppedTypes]; simp
  have traceVal : trace.val = site.state.val_types.val.length + 2 := by
    rw [thirdShape.2.2, secondShape.2.1, firstShape.2.1, poppedTypes]; simp
  have below := site.lifted.emitsIn_bindings site.emission
  have slotNe {x z : ssa.ValId} (ne : x.val ≠ z.val) :
      CoreToFullSsa.slot site.entry.params.val x ≠ CoreToFullSsa.slot site.entry.params.val z :=
    fun eq => ne (congrArg UScalar.val (CoreToFullSsa.slot_injective _ eq))
  -- the Y and F banks keep the site's bindings, the target keeps the site's values
  have oldBank : ∀ j id, site.state.lay.nx.val ≤ j → after.regs.val[j]? = some (some id) →
      site.state.regs.val[j]? = some (some id) := by
    intro j id hj hid
    rw [yAfter _ (by omega) hj] at hid
    by_cases cleared : j = clearedSlot.val
    · subst cleared
      simp [List.getElem?_set] at hid
    · rwa [List.getElem?_set_ne (Ne.symm cleared)] at hid
  have sourceSame : ∀ q, 3 ≤ q → (((s.regs.write 0 a).write 1 r).write 2 st) q = s.regs q := by
    intro q hq
    simp only [RegFile.write]
    rw [if_neg (show ¬ (2 = q) by omega), if_neg (show ¬ (1 = q) by omega), if_neg (show ¬ (0 = q) by omega)]
  have targetSame : ∀ id : ssa.ValId, id.val < site.state.val_types.val.length →
      (((landing.regs.write (CoreToFullSsa.slot site.entry.params.val cls) a).write
        (CoreToFullSsa.slot site.entry.params.val reason) r).write (CoreToFullSsa.slot site.entry.params.val trace) st)
        (CoreToFullSsa.slot site.entry.params.val id) = landing.regs (CoreToFullSsa.slot site.entry.params.val id) := by
    intro id idLow
    simp only [RegFile.write]
    rw [if_neg (slotNe (x := trace) (z := id) (by omega)), if_neg (slotNe (x := reason) (z := id) (by omega)),
      if_neg (slotNe (x := cls) (z := id) (by omega))]
  have n1 := slotNe (x := cls) (z := reason) (by omega)
  have n2 := slotNe (x := cls) (z := trace) (by omega)
  have n3 := slotNe (x := reason) (z := trace) (by omega)
  have baseLen : regs0.val.length = after.regs.val.length := by
    rw [afterRegs]; simp [alloc.vec.Vec.set_val_eq]
  -- the X bank names the three values
  have xBank : ∀ i < site.state.lay.nx.val, ∀ id, after.regs.val[i]? = some (some id) →
      (id = cls ∧ i = 0) ∨ (id = reason ∧ i = 1) ∨ (id = trace ∧ i = 2) := by
    intro i hi id hid
    rw [afterRegs] at hid
    rcases i with _ | _ | _ | i
    · simp [alloc.vec.Vec.set_val_eq, List.getElem?_set, show 0 < regs0.val.length by omega] at hid
      exact .inl ⟨hid.symm, rfl⟩
    · simp [alloc.vec.Vec.set_val_eq, List.getElem?_set, show 1 < regs0.val.length by omega] at hid
      exact .inr (.inl ⟨hid.symm, rfl⟩)
    · simp [alloc.vec.Vec.set_val_eq, List.getElem?_set, show 2 < regs0.val.length by omega] at hid
      exact .inr (.inr ⟨hid.symm, rfl⟩)
    · simp only [alloc.vec.Vec.set_val_eq] at hid
      rw [List.getElem?_set_ne (by simp <;> omega), List.getElem?_set_ne (by simp <;> omega),
        List.getElem?_set_ne (by simp <;> omega), xNone _ hi] at hid
      cases hid
  refine ⟨cls, reason, trace, dsts, dstsEq, ?_, fun row atRow => ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨final, atFinal, _, body⟩ := (site.lifted.emitsIn_retained emission).1 _ _ finalRow
    obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
    obtain ⟨rest, eq⟩ := body
    rw [← eq, instrs]
    simp
  · obtain ⟨final, atFinal, _, body⟩ := (site.lifted.emitsIn_retained emission).1 _ _ atRow
    obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
    exact body
  · intro i hi id hid
    rw [afterLay] at hi
    rcases xBank i hi id hid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [RegFile.write, n1, n2, n3, Ne.symm n1, Ne.symm n2, Ne.symm n3]
  · intro i hi id hid
    rw [afterLay] at hi hid
    have old := oldBank _ id (by omega) hid
    rw [sourceSame _ (by omega), targetSame id (below _ _ old)]
    exact site.registers.y_agree i hi id old
  · intro i hi id hid
    rw [afterLay] at hi
    rcases xBank i hi id hid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [RegFile.write]
  · intro i hi id hid
    rw [afterLay] at hi hid
    have old := oldBank _ id (by omega) hid
    rw [sourceSame _ (by omega)]
    exact site.registers.y_defined i hi id old
  · intro i hi id hid
    rw [afterLay] at hi hid
    have old := oldBank _ id (by omega) hid
    rw [sourceSame _ (by omega), targetSame id (below _ _ old)]
    exact site.registers.f_agree i hi id old
  · intro i hi id hid
    rw [afterLay] at hi hid
    have old := oldBank _ id (by omega) hid
    rw [sourceSame _ (by omega)]
    exact site.registers.f_defined i hi id old

/-- `try_case` lifts with skip `0`. -/
theorem try_case_skip {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} (atIndex : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 106#u16)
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
        Usize (core.convert.FromSame _) residual
      ok (err, next)) = _ at run
  obtain ⟨⟨outcome, next⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases outcome with
  | Err reason =>
    change Std.bind
      (ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err reason))) _ = _ at run
    simp [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok value =>
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue value)) _ = _ at run
    rw [bind_ok] at run
    exact (core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective run)).1).symm

set_option maxHeartbeats 1600000 in
/-- **`TRY-CASE-LANDING`.** A source frame at `try_case` with a pending try landing is a continuing
site: the landing's origin places the source past the handler's label at the target's reader
(`LandingOrigin`), and the production `try_case` dispatch there reads the exception into X0–X2.
`decodes` is what the instruction family decodes at any placement of the source frame (the
`try_case` row on a Y register, inside its block, one source PC wide, on a frame with at least
three X registers). -/
theorem try_case_landing {World : Type} {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {external : Exports}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    {s t s' : State World} {slot : Nat} {events : Trace}
    (pending : PendingLanding core program s.frame t.frame)
    (sourceAt : source.fetch s.frame.point = some (.reference (.tryCase slot)))
    (moves : LiftGuard.sourceStep runtime source s = .next events s')
    (labelJump : ∀ {S L : Frame}, PendingBlockLabel core S L →
      source.fetch S.point = some (.reference (.jump (S.point.pc + 1))))
    (decodes : ∀ {L : Frame} (site : FramePlacement core s.frame L), ∃ (ins : beam.BeamInstr) (y : U32) (stop : Usize),
      site.lifted.input.m.code.val[site.bytecode.val]? = some ins ∧ ins.opcode = 106#u16 ∧
      ins.args.val[0]? = some (.YReg y) ∧ site.state.bend.val[site.block.val]? = some stop ∧
      site.bytecode < stop ∧ site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1) ∧
      3 ≤ site.state.lay.nx.val) :
    ContinuingSite runtime source program core s t := by
  obtain ⟨beam, ssa, exc, sourceCaught, targetCaught, kind, pcCase, _, _, origin⟩ := pending
  -- the source step: the handler is a try handler on this slot
  have ran : LiftGuard.sourceStep runtime source s = tryCase s slot := by
    rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
    rfl
  have guard : beam.slot = slot ∧ beam.kind = .tryHandler := by
    rw [ran] at moves
    unfold tryCase at moves
    rw [sourceCaught] at moves
    simp only at moves
    split at moves
    · rename_i ok
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      exact ok
    · cases moves
  obtain ⟨slotEq, tryKind⟩ := guard
  rw [tryKind] at origin
  obtain ⟨landing, path, label⟩ := origin
  rcases pcCase with atLabel | pastLabel
  · -- at the label the source fetches a jump, not `try_case`
    have jump := labelJump label
    have samePoint : ({ s.frame with point := { s.frame.point with pc := beam.target } } : Frame).point =
        s.frame.point := by
      show ({ s.frame.point with pc := beam.target } : Point) = s.frame.point
      rw [← atLabel]
    rw [samePoint, sourceAt] at jump
    cases jump
  · obtain ⟨site0, _⟩ := label
    have frameEq : ({ ({ s.frame with point := { s.frame.point with pc := beam.target } } : Frame) with
        point := { s.frame.point with pc := beam.target + 1 } } : Frame) = s.frame := by
      show ({ s.frame with point := { s.frame.point with pc := beam.target + 1 } } : Frame) = s.frame
      rw [← pastLabel]
    have site : FramePlacement core s.frame landing := frameEq ▸ site0
    obtain ⟨ins, y, stop, code, opcode, operand, stopAt, within, nextPc, wide⟩ := decodes site
    obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
    obtain rfl := try_case_skip code opcode dispatch
    let A : FullVal := .atom (Beam.classAtom exc.cls)
    let R : FullVal := exc.reason
    let T : FullVal := .rawStacktrace exc.cls exc.stacktrace
    obtain ⟨cls, reason, trace, dsts, dstsEq, getAt, instructions, registers⟩ :=
      try_case_registers site code opcode operand dispatch stopAt within sourceCaught wide A R T
    have located := LiftSsaExt.module_function_at_of_callee unique site.linked
    obtain ⟨body, lowered, fetched⟩ := site.fetch_data_instruction projected located site.lifted.rows
      (i := 0) (by simpa using getAt) (by rfl)
    have bodyEq := LiftSsaExt.Program.lower_landing (kind := .tryHandler) lowered
    subst bodyEq
    have reader : program.fetch landing.point =
        some (.landing .tryHandler (dsts.val.map (CoreToFullSsa.slot site.entry.params.val))) := by
      simpa using fetched
    refine LiftTryLandings.try_landing (regs :=
        ((landing.regs.write (CoreToFullSsa.slot site.entry.params.val cls) A).write
          (CoreToFullSsa.slot site.entry.params.val reason) R).write (CoreToFullSsa.slot site.entry.params.val trace) T)
      site code opcode operand dispatch stopAt within path
      sourceCaught targetCaught kind slotEq tryKind sourceAt reader ?_ nextPc instructions registers
    simp [FullSsa.bindResults, LiftSsaExt.landingValues, dstsEq, A, R, T]

set_option maxHeartbeats 1600000 in
/-- **`CATCH-LANDING`.** A source frame at `catch_end` with a pending catch landing is a continuing
site: the target reads the catch value at the trampoline and jumps with it to the handler label's
block, where the origin places the source past the label with the value in X0; the production
`catch_end` dispatch there pops the handler. `decodes` is what the instruction family decodes at
any placement of the source frame with the value in X0 (the `catch_end` row inside its block, one
source PC wide). -/
theorem catch_end_landing {World : Type} {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {s t s' : State World} {slot : Nat} {events : Trace}
    (pending : PendingLanding core program s.frame t.frame)
    (sourceAt : source.fetch s.frame.point = some (.reference (.catchEnd slot)))
    (moves : LiftGuard.sourceStep runtime source s = .next events s')
    (labelJump : ∀ {S L : Frame}, PendingBlockLabel core S L →
      source.fetch S.point = some (.reference (.jump (S.point.pc + 1))))
    (decodes : ∀ {L : Frame} (value : FullVal)
      (site : FramePlacement core { s.frame with regs := s.frame.regs.write 0 value } L),
      ∃ (ins : beam.BeamInstr) (stop : Usize),
        site.lifted.input.m.code.val[site.bytecode.val]? = some ins ∧ ins.opcode = 63#u16 ∧
        site.state.bend.val[site.block.val]? = some stop ∧ site.bytecode < stop ∧
        site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    ContinuingSite runtime source program core s t := by
  obtain ⟨beam, ssa, exc, sourceCaught, targetCaught, kind, pcCase, _, _, origin⟩ := pending
  have ran : LiftGuard.sourceStep runtime source s = catchEnd runtime s slot := by
    rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
    rfl
  have guard : beam.slot = slot ∧ beam.kind = .catchHandler := by
    rw [ran] at moves
    unfold catchEnd at moves
    rw [sourceCaught] at moves
    simp only at moves
    split at moves
    · rename_i ok
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      exact ok
    · cases moves
  obtain ⟨slotEq, catchKind⟩ := guard
  rw [catchKind] at origin
  obtain ⟨landing, dst, edge, path, reader, jump, continues⟩ := origin
  let value := LiftCatchLandings.catchValue runtime exc
  obtain ⟨writes, resumed, arguments, resumes, label⟩ := continues value
  rcases pcCase with atLabel | pastLabel
  · have jumpAt := labelJump label
    have samePoint : ({ ({ s.frame with point := { s.frame.point with pc := beam.target } } : Frame) with
        regs := s.frame.regs.write 0 value } : Frame).point = s.frame.point := by
      show ({ s.frame.point with pc := beam.target } : Point) = s.frame.point
      rw [← atLabel]
    rw [samePoint, sourceAt] at jumpAt
    cases jumpAt
  · obtain ⟨site0, _⟩ := label
    have frameEq : ({ ({ ({ s.frame with point := { s.frame.point with pc := beam.target } } : Frame) with
        regs := s.frame.regs.write 0 value } : Frame) with
        point := { s.frame.point with pc := beam.target + 1 } } : Frame) =
        { s.frame with regs := s.frame.regs.write 0 value } := by
      show ({ s.frame with point := { s.frame.point with pc := beam.target + 1 }, regs := s.frame.regs.write 0 value } :
        Frame) = _
      rw [← pastLabel]
    have site : FramePlacement core { s.frame with regs := s.frame.regs.write 0 value } resumed := frameEq ▸ site0
    obtain ⟨ins, stop, code, opcode, stopAt, within, nextPc⟩ := decodes value site
    obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
    have resumedSite := production_catch_end_site site code opcode dispatch stopAt within nextPc sourceCaught
    have valueOnly : ∀ v, LiftSsaExt.landingValues runtime .catchHandler exc = [v] → v = value :=
      fun v at' => ((List.cons.inj at').1).symm
    obtain ⟨count, trace⟩ := resumes
    refine .catchLanding (resumed := { resumed with caught := none }) (writes := writes)
      path sourceCaught targetCaught kind slotEq catchKind sourceAt reader jump ?_ ?_ ?_
    · intro v at'
      obtain rfl := valueOnly v at'
      exact arguments
    · intro v at'
      obtain rfl := valueOnly v at'
      exact ⟨count, LandingPrefixAt.withCaught trace none⟩
    · intro v at'
      obtain rfl := valueOnly v at'
      exact resumedSite

end BeamcProofs.Top.LiftExLanding
