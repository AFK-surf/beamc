import BeamcProofs.Top.LiftRaiseTarget
import BeamcProofs.Top.LiftBitFloatSite
import BeamcProofs.Top.LiftErlangAtom
import BeamcProofs.Top.LiftFrameFamily
import BeamcProofs.Top.LiftExecOutcome
import BeamcProofs.Sim.BeamToSsa.LiftFuncInfoDispatch
import BeamcProofs.Sim.BeamToSsa.LiftBranchSites

/-! # The raising instructions at a placed site (F-family `try`)

`func_info` (2), `badmatch` (72), `if_end` (73), `case_end` (74), `try_case_end` (107), `raise` (108) and `badrecord`
(180). Each always raises. The target raises the same exception, into the open handler or out of the frame
(`LiftRaiseTarget`). -/

namespace BeamcProofs.Top.LiftRaiseSites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Top.LiftReadPrefix (ImmediatesLinked ArgInRange ReadDone Mono read_mono emit_constant_mono)
open BeamcProofs.Top.LiftB0Badmatch (read_same closed_rows_target)
open BeamcProofs.Top.LiftRaiseTarget (Reads raise_error_target guarded_prim_target)
open BeamcProofs.Top.LiftOpcodeSites (PlacedAt)
open BeamcProofs.Top.LiftExecOutcome (ExecOutcome)
open BeamcProofs.Top.LiftFrameFamily (single_of_lowered)
open BeamcProofs.Top.LiftFloatFamilySites (float_lowered)
open BeamcProofs.Top.LiftRecordFamilySites (arg_at)
open BeamcProofs.Top.LiftBitFloatSite (two_reads argInRange_of_lay)

open private lowerSingle from BeamcProofs.Frontend.DecodeInstructions

variable {World : Type}

set_option maxHeartbeats 1600000

/-! ## The rows that build the reason -/

/-- An emitted instruction only extends the active row. -/
theorem emit_mono {state after : FnLift} {instruction : ssa.SsaInstr} {current : U32}
    (run : FnLift.emit state instruction = ok after) (active : state.cur = some current) :
    Mono current state after := by
  obtain ⟨shape, blocks⟩ := LiftLiteral.emit_fields run
  rw [active] at blocks
  obtain ⟨original, instrs, found, updated, appended⟩ := blocks
  have inside := (List.getElem?_eq_some_iff.mp found).1
  refine ⟨by rw [shape], by rw [shape], by rw [shape]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun r atRow => ?_⟩
  obtain rfl := Option.some.inj (found.symm.trans atRow)
  refine ⟨{ original with instrs }, ?_, ⟨[instruction], appended.symm⟩⟩
  rw [updated]
  simp [inside]

/-- The label rows stay when a constant is emitted. -/
theorem emit_constant_labels {state after : FnLift} {constant : ssa.lift.TermConstant} {id : ssa.ValId}
    (run : FnLift.emit_constant state constant = ok (id, after)) : after.label_block = state.label_block := by
  unfold FnLift.emit_constant at run
  obtain ⟨⟨dst, allocated⟩, fresh, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨instruction, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨emitted, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  rw [(LiftLiteral.emit_fields emitRun).1, LiftRegisters.value_allocation_shape fresh]

/-- Emitting a constant only grows the lifter's state. -/
theorem emit_constant_grows {state after : FnLift} {constant : ssa.lift.TermConstant} {id : ssa.ValId}
    (run : FnLift.emit_constant state constant = ok (id, after)) : LiftEmissionGrowth.Grows state after := by
  unfold FnLift.emit_constant at run
  obtain ⟨⟨dst, allocated⟩, fresh, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨instruction, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨emitted, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact LiftEmissionGrowth.grows_of_keeps fun _ held =>
    (LiftEmissionGrowth.Worker.emit _ _ (LiftEmissionGrowth.Worker.new_val _ _ held _ fresh).2.1 _ emitRun).1

/-- The row of an atom constant moves the atom into its slot. -/
theorem atom_lowered {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {id : ssa.ValId} {tag : U32} {instruction : ssa.SsaInstr}
    (made : ssa.lift.constant_instr id (.Atom tag) = ok instruction) :
    CoreToFullSsa.instr f base entry instruction link =
      some (.prim ⟨.move, [.constant (.atom tag.val)], [CoreToFullSsa.slot entry id], none⟩) := by
  simp only [ssa.lift.constant_instr] at made
  obtain rfl := (Result.ok_injective made).symm
  rfl

section Targets

variable {runtime : Runtime World} {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program}
  {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core} {s t : State World}

/-- **The target of `raise_tagged`**: it reads the operand, builds `{tag, X}` and raises it. -/
theorem tagged_raise_target (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame) (uncaught : s.frame.caught = none)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {tag : U32} {arg : beam.BeamArg}
    (run : FnLift.raise_tagged site.state site.lifted.input tag arg site.bytecode = ok (.Ok (), after))
    (inRange : ArgInRange site.state arg) {src : FullBeam.Src} {x : FullVal}
    (decoded : site.context.src arg = some src) (value : src.read s.frame.regs = some x) :
    LiftMixed.RaiseTarget runtime program core s t ⟨.error, .tuple [.atom tag.val, x], .nil⟩ := by
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  obtain ⟨v, readState, tv, tagged, d, allocated, bundled, read, atomRun, allocRun, emitRun, raised⟩ :=
    LiftLiteral.raise_tagged_parts run
  unfold FnLift.const_atom_g at atomRun
  -- the states
  have readMono := read_mono read site.active
  have readCur : readState.cur = some site.current := readMono.fields.2.2.1.trans site.active
  have tagMono := emit_constant_mono atomRun readCur
  have tagCur : tagged.cur = some site.current := tagMono.fields.2.2.1.trans readCur
  have newMono := (LiftB0Map.new_val_mono (current := site.current) allocRun).1
  have newCur : allocated.cur = some site.current := newMono.fields.2.2.1.trans tagCur
  have tupleMono := emit_mono emitRun newCur
  have grows : LiftEmissionGrowth.Grows site.state bundled :=
    ((LiftEmissionGrowth.grows_of_keeps fun _ held => (LiftEmissionGrowth.Worker.read _ _ _ _ held _ read).2.1).trans
      (emit_constant_grows atomRun)).trans (LiftEmissionGrowth.grows_of_keeps fun _ held =>
        (LiftEmissionGrowth.Worker.emit _ _ (LiftEmissionGrowth.Worker.new_val _ _ held _ allocRun).2.1 _ emitRun).1)
  have allocatedShape := LiftRegisters.value_allocation_shape allocRun
  obtain ⟨bundledShape, blocks⟩ := LiftLiteral.emit_fields emitRun
  have labels : bundled.label_block = site.state.label_block := by
    have a : bundled.label_block = allocated.label_block := by rw [bundledShape]
    have b : allocated.label_block = tagged.label_block := by rw [allocatedShape]
    exact a.trans (b.trans ((emit_constant_labels atomRun).trans
      (congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read _ _ _ _ _ read))))
  refine raise_error_target setting codeFits site uncaught stopAt within dispatch
    (readMono.trans (tagMono.trans (newMono.trans tupleMono))) grows labels raised ?_
  intro lastRow lastAt later typesP litsP
  -- the rows
  obtain ⟨readRow, readAt, _⟩ := readMono.row _ site.prefixAt
  obtain ⟨tagRow, tagAt, tagGrows⟩ := tagMono.row _ readAt
  rw [newCur] at blocks
  obtain ⟨original, instrs, found, updated, appended⟩ := blocks
  have sameBlocks : allocated.blocks = tagged.blocks := by rw [allocatedShape]
  rw [sameBlocks, tagAt] at found
  obtain rfl := Option.some.inj found
  have inside := (List.getElem?_eq_some_iff.mp tagAt).1
  have tupleAt : bundled.blocks.val[site.current.val]? = some { tagRow with instrs } := by
    rw [updated, sameBlocks]
    simp [inside]
  obtain rfl := Option.some.inj (lastAt.symm.trans tupleAt)
  have later : instrs.val <+: site.original.instrs.val := later
  have laterTag : tagRow.instrs.val <+: site.original.instrs.val := by
    rw [appended] at later
    exact (List.prefix_append _ _).trans later
  have tagTypes : tagged.val_types.val <+: site.fn.val_types.val := (newMono.trans tupleMono).types.trans typesP
  have readTypes : readState.val_types.val <+: site.fn.val_types.val := tagMono.types.trans tagTypes
  have tagLits : tagged.new_lits.val <+: site.lifted.emitted.new_lits.val :=
    (newMono.trans tupleMono).lits.trans litsP
  have readFits := site.lifted.values_fit readTypes
  -- the operand
  obtain ⟨u, readSteps, readDone, readValue, readGrows⟩ := LiftReadPrefix.read_step (runtime := runtime) site
    setting.links unique site.lifted.rows (ReadDone.start site) read decoded value inRange linked
    (tagMono.lits.trans tagLits) readAt (tagGrows.trans laterTag) (types_kept_of_prefix readTypes)
    site.lifted.fits.2 (by have := readMono.types.length_le; omega)
  -- the tag
  obtain ⟨w, tagSteps, tagDone, tagValue, tagKept⟩ := LiftReadPrefix.constant_read (runtime := runtime) site
    setting.links unique site.lifted.rows readDone (pre := readState) rfl (List.prefix_refl _) atomRun readFits
    (fun _ made _ => atom_lowered made) tagAt laterTag (types_kept_of_prefix tagTypes)
  have operandValue : (CoreToFullSsa.operand site.entry.params.val v).read w.frame.regs = some x := by
    have kept := tagKept.kept v readGrows.named
    simp only [CoreToFullSsa.operand, FullSsa.Operand.read] at readValue ⊢
    rw [kept]
    exact readValue
  -- the tuple
  have reach := tagDone.grows.length_le
  have tupleRow : site.original.instrs.val[site.prefixRow.instrs.val.length +
      (tagRow.instrs.val.length - site.prefixRow.instrs.val.length)]? =
      some (.MakeTuple d (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [tv, v]))) false) := by
    obtain ⟨suffix, complete⟩ := later
    rw [Nat.add_sub_cancel' reach, ← complete, appended]
    simp
  obtain ⟨body, translated, fetched⟩ := site.fetch_data_instruction setting.links
    (LiftSsaExt.module_function_at_of_callee unique site.linked) site.lifted.rows tupleRow rfl
  have lowered : CoreToFullSsa.instr site.fn site.base site.entry.params.val
      (.MakeTuple d (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [tv, v]))) false)
      (CoreToFullSsa.programLink core real.funTable) =
      some (.prim ⟨.makeTuple, [CoreToFullSsa.operand site.entry.params.val tv,
        CoreToFullSsa.operand site.entry.params.val v], [CoreToFullSsa.slot site.entry.params.val d], none⟩) := rfl
  rw [LiftSsaExt.Program.lower_reference lowered rfl] at translated
  obtain rfl := (Option.some.inj translated).symm
  let tuple : FullVal := .tuple [.atom tag.val, x]
  have tupleStep : LiftBranchTrace.Prefix runtime program w
      (w.advance.withRegs (w.frame.regs.write (CoreToFullSsa.slot site.entry.params.val d) tuple)) [] :=
    LiftBranchTrace.Prefix.primitive (values := [.atom tag.val, x]) (results := [tuple])
      (by rw [tagDone.point]; exact fetched) (.reference _ _ _ _) (by simp [tagValue, operandValue])
      (by simp [LiftSsaExt.Primitive.eval, Prim.eval] <;> rfl) (by simp [FullSsa.bindResults])
  refine ⟨_, _, (readSteps.append tagSteps).append tupleStep, ?_, ?_, ?_⟩
  · show ({ w.frame.point with pc := w.frame.point.pc + 1 } : Point) = _
    rw [tagDone.point]
    have width : instrs.val.length = tagRow.instrs.val.length + 1 := by rw [appended]; simp
    show ({ t.frame.point with pc := t.frame.point.pc +
        (tagRow.instrs.val.length - site.prefixRow.instrs.val.length) + 1 } : Point) =
      { t.frame.point with pc := t.frame.point.pc + (instrs.val.length - site.prefixRow.instrs.val.length) }
    have moved : t.frame.point.pc + (tagRow.instrs.val.length - site.prefixRow.instrs.val.length) + 1 =
        t.frame.point.pc + (instrs.val.length - site.prefixRow.instrs.val.length) := by
      rw [width]; omega
    exact congrArg (fun pc => ({ t.frame.point with pc } : Point)) moved
  · have written : (CoreToFullSsa.operand site.entry.params.val d).read
        (w.frame.regs.write (CoreToFullSsa.slot site.entry.params.val d) tuple) = some tuple := read_same
    show ([d].map (CoreToFullSsa.operand site.entry.params.val)).mapM (FullSsa.Operand.read
      (w.frame.regs.write (CoreToFullSsa.slot site.entry.params.val d) tuple)) = some [tuple]
    simp [written]
  · -- the tuple's name is new, so no register names its slot
    have tagMonoStart := readMono.trans tagMono
    have tagFits : tagged.val_types.val.length < 2 ^ 32 := site.lifted.values_fit tagTypes
    have fresh : d.val = tagged.val_types.val.length := (LiftReadPrefix.new_val_shape allocRun tagFits).2.2
    refine tagDone.startRegisters.retarget fun j id bound => ?_
    have named : tagged.regs.val[j]? = some (some id) := by rw [tagMonoStart.fields.1]; exact bound
    have small := tagDone.below j id named
    refine if_neg fun same => ?_
    obtain rfl := CoreToFullSsa.slot_injective _ same
    omega

/-- **The target of a raise whose reason is an atom** (`if_end`). -/
theorem atom_raise_target (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame) (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {skip : Usize} {after ready : FnLift} {reason : ssa.ValId}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {tag : U32} (atomRun : FnLift.const_atom_g site.state tag = ok (reason, ready))
    (raised : FnLift.raise_error ready site.lifted.input reason site.bytecode = ok (.Ok (), after)) :
    LiftMixed.RaiseTarget runtime program core s t ⟨.error, .atom tag.val, .nil⟩ := by
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  unfold FnLift.const_atom_g at atomRun
  refine raise_error_target setting codeFits site uncaught stopAt within dispatch
    (emit_constant_mono atomRun site.active) (emit_constant_grows atomRun) (emit_constant_labels atomRun) raised ?_
  intro row rowAt later typesP _
  have mono := emit_constant_mono atomRun site.active
  have fits := site.lifted.values_fit typesP
  obtain ⟨w, steps, done, value, _⟩ := LiftReadPrefix.constant_read (runtime := runtime) site
    setting.links unique site.lifted.rows (ReadDone.start site) (pre := site.state) rfl (List.prefix_refl _) atomRun
    (by have := mono.types.length_le; omega) (fun _ made _ => atom_lowered made) rowAt later
    (types_kept_of_prefix typesP)
  exact ⟨w, _, steps, done.point, by simp [value], done.startRegisters⟩

/-- **The target of `func_info`**: the lifter accepts it only with no handler open, so the target throws
`function_clause` out of the frame. -/
theorem func_info_target (setting : Setting runtime core real program source)
    (site : FramePlacement core s.frame t.frame) (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 2#u16) :
    LiftMixed.RaiseTarget runtime program core s t ⟨.error, .atom atomFunctionClause, .nil⟩ := by
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have emptyStack := LiftFuncInfo.func_info_dispatch_empty found opcode dispatch
  have sourceClear : s.frame.handlers = [] := by
    have h := site.handlers.1
    rw [uncaught, emptyStack] at h
    simpa using h
  obtain ⟨_, typesKept, _, _⟩ := LiftB0Test.dispatch_bounds site site.lifted.rows stopAt within dispatch
  have startFits : site.state.val_types.val.length < 2 ^ 32 := by
    have grown := (LiftEmissionGrowth.lift_instr_grows dispatch).types.length_le
    have := site.lifted.values_fit typesKept
    omega
  obtain ⟨reason, instruction, final, made, finished, closedAt, finalInstrs, finalTerm⟩ :=
    LiftF0Sites.func_info_closes found opcode dispatch startFits site.active site.prefixAt
  obtain ⟨rawBody, tail, lowered, tailAt⟩ := closed_rows_target site setting.links unique site.lifted.rows
    stopAt within dispatch finished closedAt finalInstrs finalTerm (fun _ => rfl)
  have tailShape : tail = .reference (.control (.throwException .error
      (CoreToFullSsa.operand site.entry.params.val reason) (.constant .nil))) := by
    simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.exceptionClass, beamc_core.abi.EXC_ERROR] at lowered
    exact lowered.symm
  rw [tailShape] at tailAt
  have inOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length + 0]? = some instruction := by
    rw [rawBody]; simp
  have coreLowered := atom_lowered (f := site.fn) (base := site.base) (entry := site.entry.params.val)
    (link := CoreToFullSsa.programLink core real.funTable) made
  have noEdge := LiftReadPrefix.constant_no_edge made
  obtain ⟨body, translated, bodyAt⟩ := site.fetch_data_instruction setting.links
    (LiftSsaExt.module_function_at_of_callee unique site.linked) site.lifted.rows inOriginal noEdge
  rw [LiftSsaExt.Program.lower_reference coreLowered noEdge] at translated
  obtain rfl := (Option.some.inj translated).symm
  have atomEq : beamc_core.abi.ATOM_FUNCTION_CLAUSE.val = atomFunctionClause := by
    simp [beamc_core.abi.ATOM_FUNCTION_CLAUSE, atomFunctionClause]
  rw [atomEq] at bodyAt
  have constAt : program.fetch t.frame.point = some (.reference (.prim ⟨.move, [.constant (.atom atomFunctionClause)],
      [CoreToFullSsa.slot site.entry.params.val reason], none⟩)) := by simpa using bodyAt
  let regs := t.frame.regs.write (CoreToFullSsa.slot site.entry.params.val reason) (.atom atomFunctionClause)
  have prelude : LiftBranchTrace.Prefix runtime program t (t.advance.withRegs regs) [] :=
    LiftBranchTrace.Prefix.primitive (values := [FullVal.atom atomFunctionClause])
      (results := [FullVal.atom atomFunctionClause]) constAt (.reference _ _ _ _) (by simp [FullSsa.Operand.read])
      (by simp [LiftSsaExt.Primitive.eval, Prim.eval]) (by simp [FullSsa.bindResults, regs])
  have throwAt : program.fetch (t.advance.withRegs regs).frame.point = some (.reference (.control
      (.throwException .error (CoreToFullSsa.operand site.entry.params.val reason) (.constant .nil)))) := by
    simpa [State.advance, State.withRegs, State.atPc] using tailAt
  exact .saved prelude sourceClear site.handlers.2.1 (.terminal throwAt read_same rfl)

end Targets

/-! ## The decoded instructions -/

/-- A fixed raise is decoded alone. -/
theorem raise_lowered {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {r : LiftGuard.SourceRaise}
    {rest : List LiftGuard.SourceInstruction} (lowered : LiftGuard.lowerSource ctx pc ins = some (.raise r :: rest)) :
    LiftGuard.decodeRaise ctx ins = some r := by
  unfold LiftGuard.lowerSource at lowered
  split at lowered
  · rename_i is _
    exfalso
    cases is <;> cases Option.some.inj lowered
  · split at lowered
    · cases Option.some.inj lowered
    · split at lowered
      · cases Option.some.inj lowered
      · split at lowered
        · cases Option.some.inj lowered
        · split at lowered
          · rename_i found decoded
            obtain ⟨same, _⟩ := List.cons.inj (Option.some.inj lowered)
            obtain rfl := LiftGuard.SourceInstruction.raise.inj same
            exact decoded
          · obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp lowered
            cases (List.cons.inj same).1

/-- What a fixed raise says: `if_end` raises an atom, the others a tagged operand. -/
theorem raise_decoded {ctx : Frontend.Context} {ins : beam.BeamInstr} {r : LiftGuard.SourceRaise}
    (decoded : LiftGuard.decodeRaise ctx ins = some r) :
    (ins.opcode = LiftLiteral.raiseOpcode .ifEnd ∧ r = .atom beamc_core.abi.ATOM_IF_CLAUSE.val) ∨
    ∃ (kind : LiftLiteral.RaiseKind) (tag : U32) (arg : beam.BeamArg) (src : FullBeam.Src), kind ≠ .ifEnd ∧
      ins.opcode = LiftLiteral.raiseOpcode kind ∧ (∀ extra, LiftLiteral.raiseTag extra kind = ok tag) ∧
      ins.args.val[0]? = some arg ∧ ctx.src arg = some src ∧ r = .tagged tag.val src := by
  unfold LiftGuard.decodeRaise at decoded
  dsimp only at decoded
  split at decoded
  · rename_i opcode
    obtain ⟨arg, argAt, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨src, srcAt, same⟩ := Option.bind_eq_some_iff.mp decoded
    exact .inr ⟨.badMatch, _, arg, src, by simp, UScalar.eq_of_val_eq (by simpa [LiftLiteral.raiseOpcode] using opcode),
      fun _ => rfl, argAt, srcAt, (Option.some.inj same).symm⟩
  · rename_i opcode
    exact .inl ⟨UScalar.eq_of_val_eq (by simpa [LiftLiteral.raiseOpcode] using opcode), (Option.some.inj decoded).symm⟩
  · rename_i opcode
    obtain ⟨arg, argAt, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨src, srcAt, same⟩ := Option.bind_eq_some_iff.mp decoded
    exact .inr ⟨.caseEnd, _, arg, src, by simp, UScalar.eq_of_val_eq (by simpa [LiftLiteral.raiseOpcode] using opcode),
      fun _ => rfl, argAt, srcAt, (Option.some.inj same).symm⟩
  · rename_i opcode
    obtain ⟨arg, argAt, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨src, srcAt, same⟩ := Option.bind_eq_some_iff.mp decoded
    exact .inr ⟨.badRecord, _, arg, src, by simp,
      UScalar.eq_of_val_eq (by simpa [LiftLiteral.raiseOpcode] using opcode),
      fun _ => rfl, argAt, srcAt, (Option.some.inj same).symm⟩
  · cases decoded

/-- The body of a fixed raise ran to its end. -/
theorem completed {run : LiftLiteral.LiftResult Unit} {after : FnLift}
    (finished : LiftLiteral.continueLift run (fun _ next => ok (.Ok (), next)) = ok (.Ok (), after)) :
    run = ok (.Ok (), after) := by
  obtain ⟨⟨⟩, _, emitted, output⟩ := LiftLiteral.lift_continue_success finished
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective output)
  exact emitted

/-- The dispatch of a tagged raise is `raise_tagged` on its operand. -/
theorem tagged_dispatch {state after : FnLift} {input : LiftInput} {index block skip : Usize} {ins : beam.BeamInstr}
    {kind : LiftLiteral.RaiseKind} (other : kind ≠ .ifEnd) (found : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.raiseOpcode kind) {arg : beam.BeamArg} (argAt : ins.args.val[0]? = some arg)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ tag, LiftLiteral.raiseTag input.extra kind = ok tag ∧
      FnLift.raise_tagged state input tag arg index = ok (.Ok (), after) := by
  obtain ⟨emitted, _⟩ := LiftLiteral.raise_dispatch_parts found opcode run
  unfold LiftLiteral.raiseBody at emitted
  obtain ⟨tag, tagAt, body⟩ := (bind_eq_ok _ _ _).mp emitted
  refine ⟨tag, tagAt, ?_⟩
  have argRun : Slice.index_usize ins.args.deref 0#usize = ok arg := arg_at (by simpa using argAt)
  cases kind with
  | ifEnd => exact absurd rfl other
  | badMatch | caseEnd | tryCaseEnd | badRecord =>
    obtain ⟨found, indexed, body⟩ := (bind_eq_ok _ _ _).mp body
    obtain rfl := Result.ok_injective (argRun.symm.trans indexed)
    exact completed body

/-! ## The sites -/

section Sites

variable {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World} {op : Nat}

/-- **`badmatch`, `if_end`, `case_end` and `badrecord`.** -/
theorem fixed_raise {r : LiftGuard.SourceRaise}
    (p : PlacedAt runtime core real lifted folded entry s t op (.raise r))
    (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck) : ExecOutcome runtime folded lifted core s t := by
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  have decoded := raise_lowered p.lowered
  obtain ⟨reason, reads⟩ : ∃ reason, r.reason s.frame.regs = some reason := by
    cases h : r.reason s.frame.regs with
    | some reason => exact ⟨reason, rfl⟩
    | none =>
      refine absurd ?_ notStuck
      rw [LiftGuard.source_fetch_raise runtime folded s p.fetched]
      simp only [LiftGuard.SourceRaise.step, h]
  refine .raises (.fixed p.fetched reads) ?_
  rcases raise_decoded decoded with ⟨opcode, rfl⟩ | ⟨kind, tag, arg, src, other, opcode, tagIs, argAt, srcAt, rfl⟩
  · obtain ⟨emitted, _⟩ := LiftLiteral.raise_dispatch_parts p.found opcode dispatch
    unfold LiftLiteral.raiseBody LiftLiteral.raiseTag at emitted
    simp only [bind_ok] at emitted
    obtain ⟨⟨id, ready⟩, atomRun, body⟩ := (bind_eq_ok _ _ _).mp emitted
    obtain rfl := Option.some.inj reads
    exact atom_raise_target p.setting p.shape.codeFits p.site p.uncaught p.stopAt p.within dispatch atomRun
      (completed body)
  · obtain ⟨tag', tagAt, run⟩ := tagged_dispatch other p.found opcode argAt dispatch
    obtain rfl := Result.ok_injective ((tagIs _).symm.trans tagAt)
    obtain ⟨x, value, rfl⟩ := Option.map_eq_some_iff.mp reads
    exact tagged_raise_target p.setting p.shape.codeFits p.site p.uncaught p.linked p.stopAt p.within dispatch run
      (p.inRange (List.mem_of_getElem? argAt)) srcAt value

/-- `try_case_end` has one operand. -/
theorem single_try_case_end {ctx : Frontend.Context} {pc : Nat} {args : List beam.BeamArg} {src : FullBeam.Src}
    (single : lowerSingle ctx pc 107 args = some (.tryCaseEnd src)) : ∃ arg, args = [arg] ∧ ctx.src arg = some src := by
  simp only [lowerSingle] at single
  split at single
  · obtain ⟨found, srcAt, same⟩ := Option.bind_eq_some_iff.mp single
    cases Option.some.inj same
    exact ⟨_, rfl, srcAt⟩
  · cases single

/-- `raise` has the raw stack trace and the reason. -/
theorem single_re_raise {ctx : Frontend.Context} {pc : Nat} {args : List beam.BeamArg} {reads : List FullBeam.Src}
    {writes : List Nat} {fail : Option Nat}
    (single : lowerSingle ctx pc 108 args = some (.exec .reRaise reads writes fail)) :
    writes = [] ∧ fail = none ∧ ∃ trace reason traceSrc reasonSrc, args = [trace, reason] ∧
      ctx.src trace = some traceSrc ∧ ctx.src reason = some reasonSrc ∧ reads = [traceSrc, reasonSrc] := by
  simp only [lowerSingle] at single
  split at single
  · obtain ⟨_, traceAt, single⟩ := Option.bind_eq_some_iff.mp single
    obtain ⟨_, reasonAt, same⟩ := Option.bind_eq_some_iff.mp single
    cases Option.some.inj same
    exact ⟨rfl, rfl, _, _, _, _, rfl, traceAt, reasonAt, rfl⟩
  · cases single

/-- `func_info` raises `function_clause`. -/
theorem single_func_info {ctx : Frontend.Context} {pc : Nat} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (single : lowerSingle ctx pc 2 args = some i) :
    i = .raise .error (.lit (.atom atomFunctionClause)) (.lit .nil) := by
  simp only [lowerSingle] at single
  split at single
  · exact (Option.some.inj single).symm
  · cases single

/-- **`try_case_end`.** -/
theorem try_case_end_raise {src : FullBeam.Src}
    (p : PlacedAt runtime core real lifted folded entry s t 107 (.reference (.tryCaseEnd src)))
    (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck) : ExecOutcome runtime folded lifted core s t := by
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  have opcode := p.opcode
  obtain ⟨more, low, _⟩ := float_lowered p.lowered
  obtain ⟨_, single⟩ := single_of_lowered (by omega) low
  rw [opcode] at single
  obtain ⟨arg, args, srcAt⟩ := single_try_case_end single
  obtain ⟨x, value⟩ : ∃ x, src.read s.frame.regs = some x := by
    cases h : src.read s.frame.regs with
    | some x => exact ⟨x, rfl⟩
    | none =>
      refine absurd ?_ notStuck
      rw [LiftGuard.source_fetch_reference runtime folded s p.fetched]
      simp only [FullBeam.exec, h]
  refine .raises (.tryClause p.fetched value) ?_
  have opcode16 : p.ins.opcode = LiftLiteral.raiseOpcode .tryCaseEnd :=
    UScalar.eq_of_val_eq (by simpa [LiftLiteral.raiseOpcode] using opcode)
  obtain ⟨tag, tagAt, run⟩ := tagged_dispatch (kind := .tryCaseEnd) (arg := arg) (by simp) p.found opcode16
    (by simp [args]) dispatch
  obtain ⟨id, idAt, named⟩ := LiftErlangAtom.placed_try_clause p.setting p.site
  have tagIs : LiftLiteral.raiseTag p.site.lifted.input.extra .tryCaseEnd = ok id := by
    unfold LiftLiteral.raiseTag BeamcCore.Lift.ssa.program.XA_TRY_CLAUSE
    dsimp only
    unfold Array.index_usize
    rw [Std.Array.getElem?_Usize_eq, show (2#usize : Usize).val = 2 from rfl, idAt]
  obtain rfl := Result.ok_injective (tagIs.symm.trans tagAt)
  rw [← named]
  exact tagged_raise_target p.setting p.shape.codeFits p.site p.uncaught p.linked p.stopAt p.within dispatch run
    (p.inRange (by simp [args])) srcAt value

/-- **`raise`** (108): the caught class and stack trace come from the raw stack trace. -/
theorem re_raise {reads : List FullBeam.Src} {writes : List Nat} {fail : Option Nat}
    (p : PlacedAt runtime core real lifted folded entry s t 108 (.reference (.exec .reRaise reads writes fail)))
    (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck) : ExecOutcome runtime folded lifted core s t := by
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  have opcode := p.opcode
  obtain ⟨more, low, _⟩ := float_lowered p.lowered
  obtain ⟨_, single⟩ := single_of_lowered (by omega) low
  rw [opcode] at single
  obtain ⟨rfl, rfl, traceArg, reasonArg, traceSrc, reasonSrc, args, traceAt, reasonAt, rfl⟩ := single_re_raise single
  obtain ⟨values, valuesRead⟩ := LiftExecOutcome.exec_reads_run p.fetched notStuck
  obtain ⟨x, y, traceRead, reasonRead, rfl⟩ : ∃ x y, traceSrc.read s.frame.regs = some x ∧
      reasonSrc.read s.frame.regs = some y ∧ values = [x, y] := by
    cases h : traceSrc.read s.frame.regs with
    | none => simp [h] at valuesRead
    | some x =>
      cases h' : reasonSrc.read s.frame.regs with
      | none => simp [h, h'] at valuesRead
      | some y => exact ⟨x, y, rfl, rfl, by simpa [h, h'] using valuesRead.symm⟩
  let exc : Exception := ⟨(unpackStacktrace x).1, y, (unpackStacktrace x).2⟩
  have fails : ∀ (module : Nat) (q : Process World), Prim.reRaise.eval runtime module q [x, y] = .failed exc q [] :=
    fun _ _ => rfl
  refine .raises (.primitive p.fetched valuesRead (fails _ _)) ?_
  have opcode16 : p.ins.opcode = LiftLiteral.runtimeRaiseOpcode false :=
    UScalar.eq_of_val_eq (by simpa [LiftLiteral.runtimeRaiseOpcode] using opcode)
  have emission := LiftLiteral.runtime_raise_dispatch_emission (raw := false) p.found opcode16 dispatch
  simp only [Bool.false_eq_true, ↓reduceIte] at emission
  obtain ⟨first, second, stack, reason, mid, readState, edge, edged, emitted, firstAt, secondAt, firstRun, secondRun,
    excRun, primRun, closed⟩ := emission
  obtain rfl : traceArg = first := by simpa [args] using firstAt
  obtain rfl : reasonArg = second := by simpa [args] using secondAt
  have firstMono := read_mono firstRun p.site.active
  have midActive : mid.cur = some p.site.current := firstMono.fields.2.2.1.trans p.site.active
  have grows : LiftEmissionGrowth.Grows p.site.state readState :=
    LiftEmissionGrowth.grows_of_keeps fun _ held => (LiftEmissionGrowth.Worker.read _ _ _ _
      (LiftEmissionGrowth.Worker.read _ _ _ _ held _ firstRun).2.1 _ secondRun).2.1
  have labels : readState.label_block = p.site.state.label_block :=
    (congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read _ _ _ _ _ secondRun)).trans
      (congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read _ _ _ _ _ firstRun))
  have readsBoth := two_reads (program := lifted) p.setting p.site p.linked firstRun secondRun
    (p.inRange (arg := traceArg) (by simp [args]))
    (argInRange_of_lay firstMono.fields.2.1 (p.inRange (arg := reasonArg) (by simp [args])))
    traceAt traceRead reasonAt reasonRead
  refine guarded_prim_target p.setting p.shape.codeFits p.site p.uncaught p.stopAt p.within dispatch
    (firstMono.trans (read_mono secondRun midActive)) grows labels .reRaise excRun primRun closed (values := [x, y])
    (fun q => fails _ q) ?_
  intro readRow rowAt later typesP litsP
  obtain ⟨ready, events, steps, done, operands, _⟩ := readsBoth readRow rowAt later typesP litsP
  exact ⟨ready, events, steps, done.point, operands, done.startRegisters⟩

/-- **`func_info`.** -/
theorem func_info_raise {i : FullBeam.Instr}
    (p : PlacedAt runtime core real lifted folded entry s t 2 (.reference i)) :
    ExecOutcome runtime folded lifted core s t := by
  have opcode := p.opcode
  obtain ⟨more, low, _⟩ := float_lowered p.lowered
  obtain ⟨_, single⟩ := single_of_lowered (by omega) low
  rw [opcode] at single
  obtain rfl := single_func_info single
  exact .raises (.explicit p.fetched rfl rfl) (func_info_target p.setting p.site p.uncaught p.stopAt p.within p.found
    (UScalar.eq_of_val_eq (by simpa using opcode)))

end Sites

end BeamcProofs.Top.LiftRaiseSites
