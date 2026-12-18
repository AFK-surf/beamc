import BeamcProofs.Top.LiftB0Badmatch
import BeamcProofs.Top.LiftHopF0Fallthrough

/-! Exceptions/try lift side, the fixed raises (Front C): `badmatch` 72, `if_end` 73, `case_end` 74,
`try_case_end` 107, `badrecord` 180 (`LiftLiteral.RaiseKind`). The tagged ones read their operand,
build `{tag, X}` with a constant row and a `MakeTuple` row and raise it; on a handler-free state
both sides unwind to the same exit (`LiftB0Badmatch.tagged_raise_stop`, of which `badmatch_stop` is the `badMatch` instance). -/

namespace BeamcProofs.Top.LiftExRaise

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Top.LiftReadPrefix (ImmediatesLinked ArgInRange ReadDone)
open BeamcProofs.Top.LiftB0Badmatch
open scoped BeamcProofs.Sim.BeamToSsa.LiftF0Rows

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

variable {World : Type}

/-- **A successful `if_end` (73) dispatch** emits the `if_clause` constant and raises it. -/
theorem if_end_parts {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {index block skip : Usize} {tag : U32}
    (found : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.raiseOpcode .ifEnd)
    (tagIs : LiftLiteral.raiseTag input.extra .ifEnd = ok tag)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ (t : ssa.ValId) (tagged : FnLift),
      FnLift.const_atom_g state tag = ok (t, tagged) ∧
      FnLift.raise_error tagged input t index = ok (.Ok (), after) := by
  obtain ⟨body, skipEq⟩ := LiftLiteral.raise_dispatch_parts found opcode run
  refine ⟨skipEq, ?_⟩
  unfold LiftLiteral.raiseBody at body
  rw [tagIs, bind_ok] at body
  obtain ⟨⟨t, tagged⟩, atomRun, body⟩ := (bind_eq_ok _ _ _).mp body
  obtain ⟨⟨⟩, next, raised, done⟩ := LiftLiteral.lift_continue_success body
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  exact ⟨t, tagged, atomRun, raised⟩

set_option maxHeartbeats 1600000 in
/-- **The `if_end` (73) stop.** At a placement on `if_end`, on a handler-free state, the source
raises `if_clause` (`beam`); the target runs the constant row and throws it. Both unwind to the same
exit. -/
theorem if_end_stop {runtime : Runtime World} {folded : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {external : Exports}
    {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (rowsFit : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (agree : StatesAgree core program s t)
    {ins : beam.BeamInstr} {stop : Usize} {tag : U32}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.raiseOpcode .ifEnd)
    (tagIs : LiftLiteral.raiseTag site.lifted.input.extra .ifEnd = ok tag)
    (beam : LiftGuard.sourceStep runtime folded s = s.raise ⟨.error, .atom tag.val, .nil⟩)
    (clear : s.frame.handlers = []) (uncaught : s.frame.caught = none)
    (stackClear : ∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = [])
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop) :
    LiftReverse.StopSite runtime program t (LiftGuard.sourceStep runtime folded s) := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨_, tv, tagged, atomRun, raiseRun⟩ := if_end_parts code opcode tagIs dispatch
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨keptTypes, keptLits⟩ := site.lifted.emitsIn_kept emission
  have emptySite : site.state.hstack.val = [] := hstack_empty site.handlers clear uncaught
  have taggedShape : tagged = { site.state with val_types := tagged.val_types, blocks := tagged.blocks } := by
    unfold FnLift.const_atom_g FnLift.emit_constant at atomRun
    obtain ⟨⟨_, allocated'⟩, fresh, atomRun⟩ := (bind_eq_ok _ _ _).mp atomRun
    obtain ⟨_, _, atomRun⟩ := (bind_eq_ok _ _ _).mp atomRun
    obtain ⟨emitted', emitRun', atomRun⟩ := (bind_eq_ok _ _ _).mp atomRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective atomRun)
    rw [(LiftLiteral.emit_fields emitRun').1, LiftRegisters.value_allocation_shape fresh]
  have emptyT : tagged.hstack.val = [] := by rw [taggedShape]; exact emptySite
  obtain ⟨afterBlocks, afterCur', afterShape⟩ := raise_error_shape emptyT raiseRun
  have taggedTypes : tagged.val_types.val = site.state.val_types.val ++ [.Term] := by
    unfold FnLift.const_atom_g FnLift.emit_constant at atomRun
    obtain ⟨⟨_, allocated'⟩, fresh, atomRun⟩ := (bind_eq_ok _ _ _).mp atomRun
    obtain ⟨_, _, atomRun⟩ := (bind_eq_ok _ _ _).mp atomRun
    obtain ⟨emitted', emitRun', atomRun⟩ := (bind_eq_ok _ _ _).mp atomRun
    have e := Prod.mk.inj (Result.ok_injective atomRun)
    have t1 : emitted'.val_types = allocated'.val_types := by rw [(LiftLiteral.emit_fields emitRun').1]
    rw [← e.2, t1]
    exact LiftB0Tuple.new_val_types fresh
  have afterTypes : after.val_types.val = site.state.val_types.val ++ [.Term] := by
    have e1 : after.val_types = tagged.val_types := by rw [afterShape]
    rw [e1, taggedTypes]
  have typesPrefix : site.state.val_types.val <+: site.fn.val_types.val := by
    rw [site.lifted.types]; exact (by rw [afterTypes]; exact List.prefix_append _ _ : site.state.val_types.val <+: after.val_types.val).trans keptTypes
  have stateFit : site.state.val_types.val.length < 2 ^ 32 := site.lifted.values_fit typesPrefix
  obtain ⟨c, row2, made, _, _, tVal, row2At, row2Instrs⟩ :=
    LiftReadPrefix.emit_constant_shape (by unfold FnLift.const_atom_g at atomRun; exact atomRun) stateFit
      site.active site.prefixAt
  simp only [ssa.lift.constant_instr] at made
  obtain rfl := (Result.ok_injective made).symm
  have tCur : tagged.cur = site.state.cur := by rw [taggedShape]
  obtain ⟨finished, closedAt⟩ := raise_error_closes emptyT (tCur.trans site.active) row2At raiseRun
  have finalInstrs : ({ row2 with term := .Raise beamc_core.abi.EXC_ERROR tv } : ssa.SsaBlock).instrs.val =
      site.prefixRow.instrs.val ++ [.ConstAtom tv tag] := by
    show row2.instrs.val = _
    rw [row2Instrs]
  obtain ⟨rawBody, tail, lowered, tailAt⟩ := closed_rows_target site projected unique rowsFit stopAt within dispatch
    finished closedAt finalInstrs rfl (fun _ => rfl)
  have constOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length + 0]? =
      some (.ConstAtom tv tag) := by
    rw [rawBody]; simp
  have constLowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val
      (.ConstAtom tv tag) (CoreToFullSsa.programLink core funIndex) =
      some (.prim ⟨.move, [.constant (.atom tag.val)],
        [CoreToFullSsa.slot site.entry.params.val tv], none⟩) := rfl
  obtain ⟨constBody, constTranslated, constAt⟩ := site.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) rowsFit constOriginal rfl
  rw [LiftSsaExt.Program.lower_reference constLowered rfl] at constTranslated
  obtain rfl := (Option.some.inj constTranslated).symm
  let atomB : FullVal := .atom tag.val
  let regs1 := t.frame.regs.write (CoreToFullSsa.slot site.entry.params.val tv) atomB
  have p1 : LiftBranchTrace.Prefix runtime program t (t.advance.withRegs regs1) [] :=
    LiftBranchTrace.Prefix.primitive (values := [atomB]) (results := [atomB])
      (by simpa using constAt) (.reference _ _ _ _) (by simp [FullSsa.Operand.read] <;> rfl)
      (by simp [LiftSsaExt.Primitive.eval, Prim.eval] <;> rfl) (by simp [FullSsa.bindResults, regs1])
  let ready1 := t.advance.withRegs regs1
  have tailShape : tail = .reference (.control (.throwException .error
      (CoreToFullSsa.operand site.entry.params.val tv) (.constant .nil))) := by
    simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.exceptionClass, beamc_core.abi.EXC_ERROR] at lowered
    exact lowered.symm
  rw [tailShape] at tailAt
  have throwAt : program.fetch ready1.frame.point = some (.reference (.control
      (.throwException .error (CoreToFullSsa.operand site.entry.params.val tv) (.constant .nil)))) := by
    have : ready1.frame.point = { t.frame.point with pc := t.frame.point.pc +
        ([.ConstAtom tv tag] : List ssa.SsaInstr).length } := rfl
    rw [this]; exact tailAt
  have reasonRead : (CoreToFullSsa.operand site.entry.params.val tv).read ready1.frame.regs = some atomB :=
    read_same
  have targetClear : t.frame.handlers = [] := site.handlers.2.1
  have target : LiftBranchTrace.RaiseTarget runtime program s t ⟨.error, atomB, .nil⟩ :=
    .saved p1 clear targetClear (.terminal throwAt reasonRead rfl)
  obtain ⟨tr, fin, exits⟩ := LiftF0Sites.unwind_done s.process ⟨.error, atomB, .nil⟩ s.stack s.frame
    clear stackClear
  have finished' : LiftGuard.sourceStep runtime folded s = .done tr fin := beam.trans exits
  rw [finished']
  exact LiftF0Sites.raise_step_exit beam target agree finished'


/-! ### `raise` (108): re-raise a captured stack trace -/

theorem argInRange_of_lay {a b : FnLift} {arg : beam.BeamArg} (same : b.lay = a.lay)
    (inRange : ArgInRange a arg) : ArgInRange b arg := by
  cases arg <;> simp_all [ArgInRange]

theorem terminate_kept {state out : FnLift} {term : ssa.SsaTerm}
    (run : FnLift.terminate state term = ok out) :
    out.val_types = state.val_types ∧ out.new_lits = state.new_lits := by
  unfold FnLift.terminate at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨rows, closed⟩, step, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  exact ⟨rfl, rfl⟩

set_option maxHeartbeats 1600000 in
/-- **The `raise` (108) stop.** At a placement on `raise Stack Reason`, on a handler-free state,
the source re-raises `Reason` with the class and trace packed in `Stack` (`beam`); the target reads
both operands and runs the `ReRaise` primitive, which fails with the same exception. Both unwind to
the same exit. -/
theorem reraise_stop {runtime : Runtime World} {folded : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {external : Exports}
    {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (rowsFit : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (agree : StatesAgree core program s t)
    {ins : beam.BeamInstr} {first second : beam.BeamArg} {srcR srcE : FullBeam.Src} {raw reason : FullVal}
    {stop : Usize}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.runtimeRaiseOpcode false)
    (operands : ins.args.val = [first, second])
    (decodedR : site.context.src first = some srcR) (valueR : srcR.read s.frame.regs = some raw)
    (decodedE : site.context.src second = some srcE) (valueE : srcE.read s.frame.regs = some reason)
    (beam : LiftGuard.sourceStep runtime folded s =
      s.raise ⟨(unpackStacktrace raw).1, reason, (unpackStacktrace raw).2⟩)
    (clear : s.frame.handlers = []) (uncaught : s.frame.caught = none)
    (stackClear : ∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = [])
    (inRangeR : ArgInRange site.state first) (inRangeE : ArgInRange site.state second)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop) :
    LiftReverse.StopSite runtime program t (LiftGuard.sourceStep runtime folded s) := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have parts := LiftLiteral.runtime_raise_dispatch_emission code opcode dispatch
  simp only [Bool.false_eq_true, ite_false] at parts
  obtain ⟨first', second', vR, vE, readStack, readReason, edge, ready, emitted, firstAt, secondAt,
    readR, readE, edgeRun, primRun, termRun⟩ := parts
  rw [operands] at firstAt secondAt
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at firstAt secondAt
  subst firstAt secondAt
  -- the two reads
  have mono1 := LiftReadPrefix.read_mono readR site.active
  obtain ⟨_, sameLay1, sameCur1, _, sameStack1, _⟩ := mono1.fields
  have cur1 : readStack.cur = some site.current := sameCur1.trans site.active
  have mono2 := LiftReadPrefix.read_mono readE cur1
  obtain ⟨_, sameLay2, sameCur2, _, sameStack2, _⟩ := mono2.fields
  have cur2 : readReason.cur = some site.current := sameCur2.trans cur1
  have emptySite : site.state.hstack.val = [] := hstack_empty site.handlers clear uncaught
  have empty2 : readReason.hstack.val = [] := by rw [sameStack2, sameStack1]; exact emptySite
  rw [exc_edge_empty empty2] at edgeRun
  simp only [ok.injEq, Prod.mk.injEq, Std.core.result.Result.Ok.injEq] at edgeRun
  obtain ⟨rfl, rfl⟩ := edgeRun
  -- the primitive row and the terminator
  rw [FnLift.prim0] at primRun
  obtain ⟨si, siRun, primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain rfl : _ = si := Result.ok_injective siRun
  obtain ⟨emittedShape, emittedBlocks⟩ := LiftLiteral.emit_fields primRun
  rw [cur2] at emittedBlocks
  obtain ⟨row1, row1At, grows1⟩ := mono1.row _ site.prefixAt
  obtain ⟨row2, row2At, grows2⟩ := mono2.row _ row1At
  obtain ⟨row2', instrs3, found3, updated3, appended3⟩ := emittedBlocks
  rw [row2At] at found3
  obtain rfl := Option.some.inj found3
  have inside3 := (List.getElem?_eq_some_iff.mp row2At).1
  have row3At : emitted.blocks.val[site.current.val]? = some { row2 with instrs := instrs3 } := by
    rw [updated3]; simp [inside3]
  have eCur : emitted.cur = some site.current := by rw [emittedShape]; exact cur2
  obtain ⟨closedAt, finished, _, _⟩ := terminate_row termRun eCur row3At
  obtain ⟨extra2, extraEq⟩ := grows1.trans grows2
  let primRow : ssa.SsaInstr := .Prim (alloc.vec.Vec.new ssa.ValId) .ReRaise
    (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [vR, vE]))) none
  have finalInstrs : ({ { row2 with instrs := instrs3 } with term := .Unreachable } :
      ssa.SsaBlock).instrs.val = site.prefixRow.instrs.val ++ (extra2 ++ [primRow]) := by
    show instrs3.val = _
    rw [appended3, ← extraEq]
    simp [primRow]
  obtain ⟨rawBody, _, _, _⟩ := closed_rows_target site projected unique rowsFit stopAt within dispatch
    finished closedAt finalInstrs rfl (fun _ => rfl)
  -- types and literals
  obtain ⟨next, width, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨keptTypes, keptLits⟩ := site.lifted.emitsIn_kept emission
  obtain ⟨afterTypes, afterLits⟩ := terminate_kept termRun
  have eTypes : emitted.val_types = readReason.val_types := by rw [emittedShape]
  have eLits : emitted.new_lits = readReason.new_lits := by rw [emittedShape]
  have types2 : readReason.val_types.val <+: site.fn.val_types.val := by
    rw [site.lifted.types]
    have := keptTypes
    rw [afterTypes, eTypes] at this
    exact this
  have lits2 : readReason.new_lits.val <+: site.lifted.emitted.new_lits.val := by
    have := keptLits
    rw [afterLits, eLits] at this
    exact this
  have types1 : readStack.val_types.val <+: site.fn.val_types.val := mono2.types.trans types2
  have lits1 : readStack.new_lits.val <+: site.lifted.emitted.new_lits.val := mono2.lits.trans lits2
  have origEq : site.original.instrs.val = row2.instrs.val ++ [primRow] := by
    rw [rawBody, ← extraEq]; simp
  have later2 : row2.instrs.val <+: site.original.instrs.val := by rw [origEq]; exact List.prefix_append _ _
  have later1 : row1.instrs.val <+: site.original.instrs.val := grows2.trans later2
  have fit0 : site.state.val_types.val.length < 2 ^ 32 := by
    have := site.lifted.values_fit (mono1.types.trans types1); omega
  obtain ⟨ready1, pre1, done1, vRRead, readGrows1⟩ := LiftReadPrefix.read_step (runtime := runtime) site
    projected unique rowsFit (ReadDone.start site) readR decodedR valueR inRangeR linked lits1 row1At later1
    (types_kept_of_prefix types1) site.lifted.fits.2 fit0
  obtain ⟨ready2, pre2, done2, vERead, readGrows2⟩ := LiftReadPrefix.read_step (runtime := runtime) site
    projected unique rowsFit done1 readE decodedE valueE (argInRange_of_lay (sameLay1) inRangeE) linked lits2
    row2At later2 (types_kept_of_prefix types2) site.lifted.fits.2 (site.lifted.values_fit types1)
  have vRRead2 : (CoreToFullSsa.operand site.entry.params.val vR).read ready2.frame.regs = some raw := by
    show ready2.frame.regs (CoreToFullSsa.slot site.entry.params.val vR) = some raw
    rw [readGrows2.kept vR readGrows1.named]
    exact vRRead
  -- the primitive on the target
  have primOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length + extra2.length]? =
      some primRow := by
    rw [origEq, ← extraEq]; simp
  have primLowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val primRow
      (CoreToFullSsa.programLink core funIndex) =
      some (.prim ⟨.reRaise, [CoreToFullSsa.operand site.entry.params.val vR,
        CoreToFullSsa.operand site.entry.params.val vE], [], none⟩) := by
    simp [primRow, CoreToFullSsa.instr, CoreToFullSsa.prim] <;> rfl
  obtain ⟨primBody, primTranslated, primAt⟩ := site.fetch_data_instruction projected
    (LiftSsaExt.module_function_at_of_callee unique site.linked) rowsFit primOriginal rfl
  rw [LiftSsaExt.Program.lower_reference primLowered rfl] at primTranslated
  obtain rfl := (Option.some.inj primTranslated).symm
  have readyPoint : ready2.frame.point = { t.frame.point with pc := t.frame.point.pc + extra2.length } := by
    rw [done2.point, ← extraEq]; simp
  have instruction : LiftBranchTrace.RaiseInstruction runtime program ready2
      ⟨(unpackStacktrace raw).1, reason, (unpackStacktrace raw).2⟩ none :=
    .primitive (values := [raw, reason]) (by rw [readyPoint]; exact primAt) (.reference _ _ _ _)
      (by simp [vRRead2, vERead]) (by simp [LiftSsaExt.Primitive.eval, Prim.eval] <;> rfl)
  have targetClear : t.frame.handlers = [] := site.handlers.2.1
  have target : LiftBranchTrace.RaiseTarget runtime program s t
      ⟨(unpackStacktrace raw).1, reason, (unpackStacktrace raw).2⟩ :=
    .saved (pre1.append pre2) clear targetClear instruction
  obtain ⟨tr, fin, exits⟩ := LiftF0Sites.unwind_done s.process
    ⟨(unpackStacktrace raw).1, reason, (unpackStacktrace raw).2⟩ s.stack s.frame clear stackClear
  have finished' : LiftGuard.sourceStep runtime folded s = .done tr fin := beam.trans exits
  rw [finished']
  exact LiftF0Sites.raise_step_exit beam target agree finished'

end BeamcProofs.Top.LiftExRaise
