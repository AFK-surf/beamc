import BeamcProofs.Top.LiftHopF0Stops
import BeamcProofs.Opt.Extracted.LiftEffects

/-! **The `func_info` stop (Front C, G5).** A placement at the `func_info` (2) of an F0 program,
on a handler-free state: the lifter appended the constant `function_clause` atom to the open row
and closed it with `Raise error`; the linked target runs the constant move and throws, the source
raises `function_clause`. Both unwind to the same exit. -/

namespace BeamcProofs.Top.LiftF0Sites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open scoped BeamcProofs.Sim.BeamToSsa.LiftF0Rows

variable {World : Type}

/-- **A `func_info` (2) dispatch closes the open row** after appending the `function_clause`
constant, with `Raise error`. -/
theorem func_info_closes {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} {current : U32} {row : ssa.SsaBlock}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 2#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after))
    (fits : state.val_types.val.length < 2 ^ 32)
    (active : state.cur = some current) (rowAt : state.blocks.val[current.val]? = some row) :
    ∃ (reason : ssa.ValId) (instruction : ssa.SsaInstr) (final : ssa.SsaBlock),
      ssa.lift.constant_instr reason (.Atom beamc_core.abi.ATOM_FUNCTION_CLAUSE) = ok instruction ∧
      after.cur = none ∧ after.blocks.val[current.val]? = some final ∧
      final.instrs.val = row.instrs.val ++ [instruction] ∧ final.term = .Raise beamc_core.abi.EXC_ERROR reason := by
  unfold FnLift.lift_instr at run
  obtain ⟨ins', indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, insEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ indexed
  have at' : input.m.code.val[index.val]? = some ins' := by
    rw [insEq]; exact List.getElem?_eq_getElem inside
  obtain rfl := Option.some.inj (found.symm.trans at')
  rw [opcode] at run
  reduce_at run
  obtain ⟨empty, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases empty
  · simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective run)).1
  simp only [↓reduceIte] at run
  obtain ⟨⟨reason, s1⟩, atomRun, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨s2, o⟩, finRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  unfold FnLift.const_atom_g at atomRun
  obtain ⟨instruction, readRow, made, shape, _, _, readAt, appended⟩ :=
    LiftReadPrefix.emit_constant_shape atomRun fits active rowAt
  have s1cur : s1.cur = some current := by rw [shape]; exact active
  have insideRow : current.val < s1.blocks.slice.val.length := (List.getElem?_eq_some_iff.mp readAt).1
  obtain ⟨out, raised, outShape⟩ := LiftEffects.finish_raise_block s1.blocks.slice current
    beamc_core.abi.EXC_ERROR reason insideRow
  simp only [s1cur] at finRun
  rw [raised] at finRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finRun)
  have readEq : s1.blocks.slice.val[current.val] = readRow := (List.getElem?_eq_some_iff.mp readAt).2
  refine ⟨reason, instruction, { readRow with term := .Raise beamc_core.abi.EXC_ERROR reason }, made, rfl, ?_,
    appended, rfl⟩
  change out.val[current.val]? = _
  rw [outShape, List.getElem?_set_self insideRow, readEq]

/-- `matched_raise_site_exit` from a source step that raises. -/
theorem raise_step_exit {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {s t : State World}
    {exception : Exception} {trace : Trace} {final : Final}
    (beam : LiftGuard.sourceStep runtime source s = s.raise exception)
    (ssaSite : LiftBranchTrace.RaiseTarget runtime program s t exception)
    (agreement : StatesAgree core program s t)
    (exits : LiftGuard.sourceStep runtime source s = .done trace final) :
    LiftReverse.StopSite runtime program t (.done trace final) := by
  have raised : s.raise exception = .done trace final := beam.symm.trans exits
  cases ssaSite with
  | @saved ready setupEvents setup sourceClear targetClear instr =>
    have saved : List.Forall₂ (SavedFramesAgree core program) s.stack ready.stack := by
      rw [setup.stack]
      exact agreement.saved
    have targetExit := paired_saved_exit saved s.process ready.process exception s.frame ready.frame
      sourceClear (setup.handlers.trans targetClear) raised
    exact .done setup.steps setup.silent (instr.run.trans targetExit) rfl
  | current _ handler _ _ _ =>
    rw [State.raise, unwind.eq_def] at raised
    simp only [handler] at raised
    cases raised

/-- **A dispatch that appends one instruction and closes the row**, at a placement: the row survives
emission and compaction, its original form is the prefix and the instruction, and the target point
after the instruction fetches the linked terminator. -/
theorem closed_appended_target {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {s t : Frame}
    (site : FramePlacement core s t)
    {program : LiftSsaExt.Program} {external : Exports} (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {skip stop : Usize} {after : FnLift} {term : ssa.SsaTerm} {instruction : ssa.SsaInstr} {final : ssa.SsaBlock}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (finished : after.cur = none)
    (closedAt : after.blocks.val[site.current.val]? = some final)
    (finalInstrs : final.instrs.val = site.prefixRow.instrs.val ++ [instruction])
    (finalTerm : final.term = term)
    (fixed : ∀ map : Slice U32, ssa.verify.remap_term term map = ok term) :
    site.original.instrs.val = site.prefixRow.instrs.val ++ [instruction] ∧
    ∃ tail, LiftSsaExt.termBlock site.fn site.base site.entry.params.val term (CoreToFullSsa.programLink core) =
        some tail ∧ program.fetch { t.point with pc := t.point.pc + 1 } = some tail := by
  obtain ⟨next, following, suffix⟩ :=
    site.lifted.emitsIn_terminator site.emission site.active stopAt within dispatch finished
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.rMax, U32.numBits] at this
    omega
  have finalRow := LiftClosedRows.closed_row_final site.lifted site.emission site.active dispatch finished
    (List.getElem?_eq_some_iff.mp closedAt).1 following suffix bounded
  rw [← finalRow, site.originalAt] at closedAt
  have rawEq := Option.some.inj closedAt
  have rawBody : site.original.instrs.val = site.prefixRow.instrs.val ++ [instruction] := by
    rw [rawEq]; exact finalInstrs
  have rawTerm : site.original.term = term := by rw [rawEq]; exact finalTerm
  refine ⟨rawBody, ?_⟩
  obtain ⟨visited, _, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, mapped, final', header, _, rank, remap, finalAt, _, _, termAt, instructions⟩ :=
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
  have termEq : site.row.term = term := termAt.trans (Result.ok_injective keepTerm).symm
  obtain ⟨entry, tail, entryAt, lowered, fetched, _⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed
      (LiftSsaExt.module_function_at_of_callee unique site.linked) site.dense.val site.row site.rowAt
  rw [site.entryAt] at entryAt
  obtain rfl := Option.some.inj entryAt
  rw [termEq] at lowered
  have offsetEq : site.offset + 1 = site.row.instrs.val.length := by
    have := site.offsetEq
    have lower := site.widthLower
    have lengths : site.original.instrs.val.length = site.prefixRow.instrs.val.length + 1 := by
      rw [rawBody]; simp
    omega
  refine ⟨tail, lowered, ?_⟩
  rw [site.targetPc]
  simp only
  rw [Nat.add_assoc, offsetEq]
  exact fetched

/-- **`FuncInfoStopF0`.** -/
theorem funcInfoStopF0 (inputs : F0Inputs) (consts : ConstInputs) : FuncInfoStopF0 := by
  intro World runtime core _inst real lifted folded s t ins setting allowed site found op fetchedAt clear
    stackClear agree
  have opcode16 : ins.opcode = 2#u16 := UScalar.eq_of_val_eq (by simpa using op)
  obtain ⟨stop, stopAt, within⟩ := inputs.inside runtime core real lifted folded s t _ setting site
    fetchedAt (by simp [instrFamily])
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have valuesFit := consts.valuesFit runtime core real lifted folded s.frame t.frame setting site
  obtain ⟨reason, instruction, final, made, finished, closedAt, finalInstrs, finalTerm⟩ :=
    func_info_closes found opcode16 dispatch valuesFit site.active site.prefixAt
  simp only [ssa.lift.constant_instr] at made
  obtain rfl := (Result.ok_injective made).symm
  have unique := inputs.uniqueIds core real
  have fitsRows := inputs.fits runtime core real lifted folded s.frame t.frame setting site
  obtain ⟨rawBody, tail, lowered, tailAt⟩ := closed_appended_target site setting.links unique fitsRows
    stopAt within dispatch finished closedAt finalInstrs finalTerm (fun _ => rfl)
  have tailShape : tail = .reference (.control (.throwException .error
      (CoreToFullSsa.operand site.entry.params.val reason) (.constant .nil))) := by
    simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.exceptionClass, beamc_core.abi.EXC_ERROR] at lowered
    exact lowered.symm
  rw [tailShape] at tailAt
  -- the constant move at the placement
  have inOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length + 0]? =
      some (.ConstAtom reason beamc_core.abi.ATOM_FUNCTION_CLAUSE) := by
    rw [rawBody]; simp
  have coreLowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val
      (.ConstAtom reason beamc_core.abi.ATOM_FUNCTION_CLAUSE) (CoreToFullSsa.programLink core) =
      some (.prim ⟨.move, [.constant (.atom beamc_core.abi.ATOM_FUNCTION_CLAUSE.val)],
        [CoreToFullSsa.slot site.entry.params.val reason], none⟩) := rfl
  obtain ⟨body, translated, bodyAt⟩ := site.fetch_data_instruction setting.links
    (LiftSsaExt.module_function_at_of_callee unique site.linked) fitsRows inOriginal rfl
  rw [LiftSsaExt.Program.lower_reference coreLowered rfl] at translated
  obtain rfl := (Option.some.inj translated).symm
  have constAt : lifted.fetch t.frame.point = some (.reference (.prim ⟨.move,
      [.constant (.atom beamc_core.abi.ATOM_FUNCTION_CLAUSE.val)],
      [CoreToFullSsa.slot site.entry.params.val reason], none⟩)) := by simpa using bodyAt
  have atomEq : beamc_core.abi.ATOM_FUNCTION_CLAUSE.val = atomFunctionClause := by
    simp [beamc_core.abi.ATOM_FUNCTION_CLAUSE, atomFunctionClause]
  rw [atomEq] at constAt
  let regs := t.frame.regs.write (CoreToFullSsa.slot site.entry.params.val reason) (.atom atomFunctionClause)
  have prelude : LiftBranchTrace.Prefix runtime lifted t (t.advance.withRegs regs) [] :=
    LiftBranchTrace.Prefix.primitive (values := [FullVal.atom atomFunctionClause])
      (results := [FullVal.atom atomFunctionClause]) constAt (.reference _ _ _ _) (by simp [FullSsa.Operand.read])
      (by simp [LiftSsaExt.Primitive.eval, Prim.eval]) (by simp [FullSsa.bindResults, regs])
  have throwAt : lifted.fetch (t.advance.withRegs regs).frame.point = some (.reference (.control
      (.throwException .error (CoreToFullSsa.operand site.entry.params.val reason) (.constant .nil)))) := by
    simpa [State.advance, State.withRegs, State.atPc] using tailAt
  have reasonRead : (CoreToFullSsa.operand site.entry.params.val reason).read (t.advance.withRegs regs).frame.regs =
      some (.atom atomFunctionClause) := by
    simp [CoreToFullSsa.operand, FullSsa.Operand.read, State.advance, State.withRegs, State.atPc, regs,
      RegFile.write]
  have targetClear : t.frame.handlers = [] := site.handlers.2.1
  have target : LiftBranchTrace.RaiseTarget runtime lifted s t ⟨.error, .atom atomFunctionClause, .nil⟩ :=
    .saved prelude clear targetClear (.terminal throwAt reasonRead rfl)
  have beam : LiftGuard.sourceStep runtime folded s = s.raise ⟨.error, .atom atomFunctionClause, .nil⟩ := by
    rw [LiftGuard.source_fetch_reference runtime folded s fetchedAt]
    simp [FullBeam.exec, FullBeam.Src.read]
  obtain ⟨tr, fin, exits⟩ := unwind_done s.process ⟨.error, .atom atomFunctionClause, .nil⟩ s.stack s.frame
    clear stackClear
  have done : LiftGuard.sourceStep runtime folded s = .done tr fin := beam.trans exits
  rw [done]
  exact raise_step_exit beam target agree done

/-- **`STOPS-F0`** over the F0 sites' named inputs and `F0PlacedOrLabel`. -/
theorem stopsF0 (inputs : F0Inputs) (consts : ConstInputs) (placedOrLabel : F0PlacedOrLabel) : StopsF0 :=
  stopsF0_of inputs placedOrLabel (funcInfoStopF0 inputs consts)

end BeamcProofs.Top.LiftF0Sites
