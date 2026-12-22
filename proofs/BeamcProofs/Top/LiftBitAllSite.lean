import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftBitGetSites
import BeamcProofs.Top.LiftFreeSite
import BeamcProofs.Top.LiftFreshRow
import BeamcProofs.Top.LiftNifStart
import BeamcProofs.Top.LiftB0TypeTests
import BeamcProofs.Top.LiftHop.BsMatchDispatch

/-! # `bs_get_binary2` with the literal size `all` (G4 `binary`, 119)

The lifter emits the rest of the context (`BsGetTail`), behind a unit test (`BsTestUnit`) when the unit is above one:

* `all_plain_site`: the unit 1, one row without an edge;
* `all_tested_site`: a larger unit. The test closes the row; the tail is the first row of the continuation. A failing
  test enters the fail label (`guard_fail_arm`). A passing one is a silent prefix of the target: the test, its branch
  and the header of the continuation row (`grown_row_reached`); the tail then returns the source's result.
* `get_binary_opcode`: the opcode, with `LiftBitGetSites.get_binary_sized` for the other sizes.
-/

namespace BeamcProofs.Top.LiftBitAllSite

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftLiteral (bitstringOpcode oneValue)
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftExecOutcome
open BeamcProofs.Top.LiftReadPrefix
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftBitDecode
open BeamcProofs.Top.LiftBitReadSites (context_reads)
open BeamcProofs.Top.LiftBitReadPrims (heap_of_same)
open BeamcProofs.Top.LiftRecordFamilySites (dst_of_register arg_at failTarget_cases read_one)
open BeamcProofs.Top.LiftBitGetSites (atom_name_all decoded_unit fixed_edges all_bytes get_binary_sized)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

open private atomName from BeamcProofs.Frontend.DecodeInstructions
open private getCtx evalIndependent from BeamcProofs.Spec.FullPrim
open private primitiveBlock continuation_none from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open private bitstringBody binaryBitField binaryAll binary_all_eq readBitOperand bitstring_dispatch_parts
  from BeamcProofs.Sim.BeamToSsa.LiftRelocBitstring

set_option maxHeartbeats 2000000

variable {World : Type}

/-! ## The primitives -/

/-- The source instruction is defined on a live match context alone. -/
theorem get_all_live {runtime : Runtime World} {caller unit : Nat} {p : Process World} {value : FullVal}
    (safe : (Prim.bsGetBinaryAll unit).eval runtime caller p [value] ≠ .malformed) :
    ∃ address ctx, value = .matchCtx address ∧ p.heap[address]? = some ctx := by
  cases value
  case matchCtx address =>
    cases live : p.heap[address]? with
    | none =>
      exfalso
      apply safe
      simp only [Prim.eval, evalIndependent, getCtx, live, Option.map_none]
    | some ctx => exact ⟨address, ctx, rfl, live⟩
  all_goals
    exfalso
    apply safe
    simp only [Prim.eval, evalIndependent, getCtx]

/-- The source instruction on a live context: the rest, when the unit divides its length. -/
theorem get_all_eval (runtime : Runtime World) (caller unit : Nat) {p : Process World} {address : Nat}
    {ctx : MatchCtx} (live : p.heap[address]? = some ctx) :
    (Prim.bsGetBinaryAll unit).eval runtime caller p [.matchCtx address] =
      if ctx.remaining % max 1 unit = 0 then
        .values [.bitstring ⟨ctx.slice.bits.drop ctx.position⟩] p [] else .failed badarg p [] := by
  simp only [Prim.eval, evalIndependent, getCtx, live, Option.map_some]

/-- The lifted tail read on a live context. -/
theorem get_tail_eval (runtime : Runtime World) (caller : Nat) {p : Process World} {address : Nat}
    {ctx : MatchCtx} (live : p.heap[address]? = some ctx) :
    Prim.bsGetTail.eval runtime caller p [.matchCtx address] =
      .values [.bitstring ⟨ctx.slice.bits.drop ctx.position⟩] p [] := by
  simp only [Prim.eval, evalIndependent, getCtx, live, Option.map_some]

/-! ## The lifter's steps -/

/-- The parts of the `all` form: the context read, then the tail read, behind a unit test when the unit is above
one. -/
theorem all_parts {st after : FnLift} {input : LiftInput} {operands : Slice beam.BeamArg} {index : Usize}
    (run : binaryAll st input operands index = ok (.Ok (), after)) :
    ∃ (container unitArg : beam.BeamArg) (v : ssa.ValId) (ready : FnLift) (unit : U64),
      Slice.index_usize operands 1#usize = ok container ∧
      FnLift.read st input container index = ok (.Ok v, ready) ∧
      Slice.index_usize operands 4#usize = ok unitArg ∧
      BeamcCore.Lift.ssa.lift.uval unitArg = ok unit ∧
      ((¬ UScalar.cast .U32 unit > 1#u32 ∧
          LiftLiteral.primitiveWrite ready input operands 6#usize .BsGetTail (oneValue v) none index =
            ok (.Ok (), after)) ∨
        (UScalar.cast .U32 unit > 1#u32 ∧ ∃ (failure : beam.BeamArg) (label : U32) (tested : FnLift),
          Slice.index_usize operands 0#usize = ok failure ∧
          BeamcCore.Lift.ssa.lift.label_of failure = ok label ∧
          FnLift.test ready input (.BsTestUnit (UScalar.cast .U32 unit)) (oneValue v) label index =
            ok (.Ok (), tested) ∧
          LiftLiteral.primitiveWrite tested input operands 6#usize .BsGetTail (oneValue v) none index =
            ok (.Ok (), after))) := by
  unfold binaryAll at run
  obtain ⟨v, ready, readRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold readBitOperand at readRun
  obtain ⟨container, cAt, readRun⟩ := (bind_eq_ok _ _ _).mp readRun
  obtain ⟨unitArg, uAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨unit, unitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  refine ⟨container, unitArg, v, ready, unit, cAt, readRun, uAt, unitRun, ?_⟩
  by_cases above : UScalar.cast .U32 unit > 1#u32
  · rw [if_pos above] at run
    obtain ⟨failure, fAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨label, labelAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨⟩, tested, testRun, run⟩ := LiftLiteral.lift_continue_success run
    exact .inr ⟨above, failure, label, tested, fAt, labelAt, testRun, run⟩
  · rw [if_neg above] at run
    exact .inl ⟨above, run⟩

/-- **The source takes the literal size `all` only where the lifter does** (converse of `atom_name_all`). -/
theorem all_atom_name {ctx : Frontend.Context} {input : LiftInput} (sameModule : ctx.module = input.m)
    {st : FnLift} {arg : beam.BeamArg} {nm : Str} (all : atomName ctx.module arg = some "all")
    (named : FnLift.atom_name st input arg = ok nm) :
    Str.Insts.CoreCmpPartialEqStr.eq nm (toStr "all") = ok true := by
  cases arg
  case Atom i =>
    simp only [FnLift.atom_name, lift, bind_ok] at named
    obtain ⟨str, sAt, named⟩ := (bind_eq_ok _ _ _).mp named
    obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ sAt
    have at' : ctx.module.atoms.val[i.val]? = some input.m.atoms.val[(UScalar.cast .Usize i).val] := by
      rw [sameModule, ← BeamcProofs.Lift.AtomTable.cast_u32_usize i]; exact List.getElem?_eq_getElem inside
    simp only [atomName, at'] at all
    unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref at named
    split at named
    · obtain rfl := (Result.ok_injective named).symm
      unfold Str.Insts.CoreCmpPartialEqStr.eq
      have bytes := congrArg beamc_core.utf8Bytes (Option.some.inj all)
      rw [all_bytes] at bytes
      simpa [Slice.from_val] using bytes
    · simp at named
  all_goals simp [atomName] at all

/-- The linked row of the unit test: the reference `bsEnsureAtLeast` with a raw-Boolean result. -/
theorem test_unit_body {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : Option CoreToFullSsa.FunIndexTable} {cond context : ssa.ValId}
    {unit : U32} {instruction : ssa.SsaInstr} {body : LiftSsaExt.Block}
    (made : ssa.lift.result_primitive cond (.BsTestUnit unit) (oneValue context) none = ok instruction)
    (condType : f.val_types.val[cond.val]? = some .Bool)
    (lowered : program.lowerInstr (.ofProgram core) f base entry instruction
      (CoreToFullSsa.programLink core link) = some body) :
    LiftSsaExt.PrimitiveBlock (.reference (.bsEnsureAtLeast 0 unit.val false)) [CoreToFullSsa.operand entry context]
      [CoreToFullSsa.slot entry cond] none body := by
  obtain ⟨dsts, rfl, outputs⟩ := LiftControl.result_primitive_spec made
  have argsVal : (oneValue context).val = [context] := rfl
  cases program with
  | reference old =>
    simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  | extended tables code =>
    simp only [LiftSsaExt.Program.lowerInstr] at lowered
    simp [LiftSsaExt.instr, LiftSsaExt.callEdge, primitiveBlock, CoreToFullSsa.instr, CoreToFullSsa.prim,
      LiftSsaExt.primitiveWithOperands, LiftSsaExt.prim, outputs, continuation_none, argsVal,
      CoreToFullSsa.resultRep, CoreToFullSsa.boxedFor, condType] at lowered
    subst lowered
    exact .reference _ _ _ _

/-! ## The sites -/

variable {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World}
  {instruction : LiftGuard.SourceInstruction}

/-- **The `all` form with a unit above one**: the test closes the row, the tail read stands on the continuation. -/
theorem all_tested_site (p : PlacedAt runtime core real lifted folded entry s t 119 instruction)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr p.site.state p.site.lifted.input p.site.bytecode p.site.block =
      ok (.Ok skip, after)) (skipZero : skip = 0#usize)
    {ms dstArg : beam.BeamArg} {v : ssa.ValId} {readState tested : FnLift} {word label : U32}
    {operands : Slice beam.BeamArg} {destIndex : Usize}
    (readRun : FnLift.read p.site.state p.site.lifted.input ms p.site.bytecode = ok (.Ok v, readState))
    (msRange : ArgInRange p.site.state ms)
    (testRun : FnLift.test readState p.site.lifted.input (.BsTestUnit word) (oneValue v) label p.site.bytecode =
      ok (.Ok (), tested))
    (argD : Slice.index_usize operands destIndex = ok dstArg)
    (body : LiftLiteral.primitiveWrite tested p.site.lifted.input operands destIndex .BsGetTail (oneValue v) none
      p.site.bytecode = ok (.Ok (), after))
    {dst : LiftFrame.Register} (names : LiftDstNames.Names dstArg dst) (dstRange : dst.inRange p.site.state)
    (aliasFree : dst.unaliased p.site.state)
    (listed : ∀ (st : FnLift) (e0 : BeamcCore.Lift.ssa.lift.Eff),
      FnLift.effect_of st p.site.lifted.input p.site.bytecode = ok (.Ok e0) → label ∈ e0.edges.val)
    {sv : FullBeam.Src} {unit pc address : Nat} {ctx : MatchCtx} (unitVal : word.val = unit)
    (msDec : p.site.context.src ms = some sv) (value : sv.read s.frame.regs = some (.matchCtx address))
    (live : s.process.heap[address]? = some ctx) (failPc : p.site.context.pc label.val = some pc)
    (fetched : folded.fetch s.frame.point =
      some (.reference (.exec (.bsGetBinaryAll unit) [sv] [dst.beamSlot] (some pc))))
    (nextPc : p.site.context.offsets[p.site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  have projected := p.setting.links
  have fits := p.site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  -- the context read
  have first := read_mono readRun p.site.active
  have readActive : readState.cur = some p.site.current := first.fields.2.2.1.trans p.site.active
  obtain ⟨readRow, readRowAt, _⟩ := first.row _ p.site.prefixAt
  -- the tail read's parts
  unfold LiftLiteral.primitiveWrite at body
  obtain ⟨⟨d, emitted⟩, primRun, body⟩ := (bind_eq_ok _ _ _).mp body
  unfold LiftLiteral.writeResult at body
  simp only [argD, bind_ok] at body
  unfold LiftLiteral.writeOperand at body
  obtain ⟨⟨⟩, final, writeRun, finished⟩ := LiftLiteral.lift_continue_success body
  obtain ⟨_, finalEq⟩ := Prod.mk.inj (Result.ok_injective finished)
  subst final
  have writeKept := LiftFreeSite.write_shape writeRun
  have tailGrows : LiftEmissionGrowth.Grows tested after := prim1_write_grows primRun writeRun
  rw [names.write] at writeRun
  obtain ⟨rowsFit, typesKept, litsKept, valuesFit⟩ :=
    LiftB0Test.dispatch_bounds p.site fits p.stopAt p.within dispatch
  have afterTypes : after.val_types.val = tested.val_types.val ++ [.Term] :=
    (congrArg (fun st : FnLift => st.val_types.val) writeKept).trans (LiftB0Test.prim1_types primRun)
  have testedValues : tested.val_types.val.length < 2 ^ 32 := by
    have bound := valuesFit
    rw [afterTypes, List.length_append, List.length_singleton] at bound
    omega
  -- the test and the branch
  obtain ⟨cond, testInstr, instrs, cont, failureB, failureArgs, testedS, made, appended, condNum, targeted,
    contVal, movedT, testedTypes, testedLits, closedT, testedRegs, testedHstack, branchRun, contRow, contAtT,
    contEmpty⟩ := LiftB0Test.test_shape testRun testedValues (tailGrows.rows.length_le.trans rowsFit) readActive
      readRowAt
  obtain ⟨_, _, regsT, paramsT, labelsT, numbersT, hstackT, _⟩ := LiftB0Test.branch_on_fields branchRun
  have noEdge : ssa.verify.instr_edge testInstr = ok none := by
    obtain ⟨_, rfl, _⟩ := LiftControl.result_primitive_spec made
    rfl
  -- the tail row on the continuation
  obtain ⟨tailInstr, tailInstrs, tailMade, emittedEq, _, dVal, emittedBlocks, tailInstrsVal⟩ :=
    LiftB0Test.prim1_shape primRun testedValues movedT contAtT
  obtain ⟨tailDsts, rfl, tailDstsVal⟩ := LiftControl.result_primitive_spec tailMade
  have contNe : cont ≠ p.site.current := by
    intro same
    have := (List.getElem?_eq_some_iff.mp readRowAt).1
    rw [same] at contVal
    omega
  have contInside : cont.val < tested.blocks.val.length := (List.getElem?_eq_some_iff.mp contAtT).1
  have blocksA : after.blocks.val =
      tested.blocks.val.set cont.val ({ contRow with instrs := tailInstrs } : ssa.SsaBlock) :=
    (congrArg (fun st : FnLift => st.blocks.val) writeKept).trans emittedBlocks
  have closedAt : after.blocks.val[p.site.current.val]? = some ({ readRow with
      instrs := instrs,
      term := .Branch cond cont (alloc.vec.Vec.new ssa.ValId) failureB failureArgs } : ssa.SsaBlock) := by
    rw [blocksA, List.getElem?_set_ne (fun same => contNe (UScalar.eq_of_val_eq same))]
    exact closedT
  have contAt : after.blocks.val[cont.val]? = some ({ contRow with instrs := tailInstrs } : ssa.SsaBlock) := by
    rw [blocksA, List.getElem?_set_self contInside]
  have tailOnly : tailInstrs.val = [.Prim tailDsts .BsGetTail (oneValue v) none] := by
    rw [tailInstrsVal, contEmpty]; rfl
  -- the fields the tail read keeps
  have moved : after.cur = some cont :=
    ((congrArg (fun st : FnLift => st.cur) writeKept).trans
      (congrArg (fun st : FnLift => st.cur) emittedEq)).trans movedT
  have litsA : after.new_lits = tested.new_lits :=
    (congrArg (fun st : FnLift => st.new_lits) writeKept).trans
      (congrArg (fun st : FnLift => st.new_lits) emittedEq)
  have paramsA : after.param_regs = tested.param_regs :=
    (congrArg (fun st : FnLift => st.param_regs) writeKept).trans
      (congrArg (fun st : FnLift => st.param_regs) emittedEq)
  have labelsA : after.label_block = tested.label_block :=
    (congrArg (fun st : FnLift => st.label_block) writeKept).trans
      (congrArg (fun st : FnLift => st.label_block) emittedEq)
  have numbersA : after.ssa_of = tested.ssa_of :=
    (congrArg (fun st : FnLift => st.ssa_of) writeKept).trans
      (congrArg (fun st : FnLift => st.ssa_of) emittedEq)
  have hstackA : after.hstack = tested.hstack :=
    (congrArg (fun st : FnLift => st.hstack) writeKept).trans
      (congrArg (fun st : FnLift => st.hstack) emittedEq)
  have emittedRegs : emitted.regs = readState.regs :=
    ((congrArg (fun st : FnLift => st.regs) emittedEq).trans regsT).trans testedRegs
  have grown := LiftEmissionGrowth.lift_instr_grows dispatch
  have layoutA : after.lay = p.site.state.lay := grown.lay
  have emittedLay : emitted.lay = p.site.state.lay :=
    (congrArg (fun st : FnLift => st.lay) writeKept).symm.trans layoutA
  have stackA : after.hstack = p.site.state.hstack :=
    (hstackA.trans hstackT).trans (testedHstack.trans first.fields.2.2.2.2.1)
  -- the read row in the emitted function
  have readTypes : readState.val_types.val <+: after.val_types.val := by
    rw [afterTypes, testedTypes, List.append_assoc]; exact List.prefix_append _ _
  have readLits : readState.new_lits.val <+: p.site.lifted.emitted.new_lits.val := by
    rw [← testedLits, ← litsA]; exact litsKept
  have closed := LiftClosedRows.closed_row_final p.site.lifted p.site.emission p.site.active p.stopAt p.within
    dispatch (by rw [moved]; intro same; exact contNe (Option.some.inj same))
    (List.getElem?_eq_some_iff.mp closedAt).1 (by
      have := fits
      rw [BeamcProofs.Ssa.none_val] at this
      simp [U32.max, U32.numBits] at this
      omega)
  have readLater : readRow.instrs.val <+: p.site.original.instrs.val := by
    have rawAt := closedAt
    rw [← closed, p.site.originalAt] at rawAt
    rw [Option.some.inj rawAt]; show readRow.instrs.val <+: instrs.val
    rw [appended]; exact List.prefix_append _ _
  obtain ⟨ready, readPrefix, done, subjectRead, grows⟩ :=
    read_step (runtime := runtime) p.site projected unique fits (ReadDone.start p.site) readRun msDec value msRange
      p.linked readLits readRowAt readLater (types_kept_of_prefix (readTypes.trans typesKept)) p.site.lifted.fits.2
      (by have := (first.types.trans readTypes).length_le; omega)
  -- the fail label
  obtain ⟨dest, named, numbered, present, edge⟩ := LiftB0Arms.target_label_edge targeted
  have bounds := congrArg (fun table : LiftBoundsFields.EffectTable => table.2.2.1)
    (LiftBoundsFields.lift_instr_bounds dispatch)
  simp only [LiftBoundsFields.effectTable] at bounds
  have labels : testedS.label_block = p.site.state.label_block := (labelsA.trans labelsT).symm.trans bounds
  have params : testedS.param_regs = p.site.state.param_regs := (paramsA.trans paramsT).symm.trans grown.params
  have numbers : testedS.ssa_of = p.site.state.ssa_of := (numbersA.trans numbersT).symm.trans grown.numbers
  have regs : testedS.regs = p.site.state.regs := testedRegs.trans first.fields.1
  have named' : LiftHandlerAnalysis.LabelBlock p.site.state label dest := by
    obtain ⟨number, at_, ne, eq⟩ := named
    exact ⟨number, by rw [← labels]; exact at_, ne, eq⟩
  have numbered' : p.site.state.ssa_of.val[dest.val]? = some failureB := by rw [← numbers]; exact numbered
  -- the test on the target
  have condType : p.site.fn.val_types.val[cond.val]? = some .Bool :=
    types_kept_of_prefix typesKept cond .Bool (by rw [afterTypes, testedTypes, condNum]; simp)
  have lowers : ∀ row, lifted.lowerInstr (.ofProgram core) p.site.fn p.site.base p.site.entry.params.val testInstr
      (CoreToFullSsa.programLink core real.funTable) = some row →
      LiftSsaExt.PrimitiveBlock (.reference (.bsEnsureAtLeast 0 word.val false))
        [CoreToFullSsa.operand p.site.entry.params.val v] [CoreToFullSsa.slot p.site.entry.params.val cond] none
        row := fun _ lowered => test_unit_body made condType lowered
  have liveT : t.process.heap[address]? = some ctx := by
    rw [← heap_of_same p.agree.process]; exact live
  have liveReady : ready.process.heap[address]? = some ctx := by rw [readPrefix.process]; exact liveT
  have testEval := (LiftBinaryEvalAgree.bsTestUnit_agree runtime ready.currentModule (unit := word.val) liveReady).1
  have testRead : [CoreToFullSsa.operand p.site.entry.params.val v].mapM (FullSsa.Operand.read ready.frame.regs) =
      some [.matchCtx address] := by simp [subjectRead]
  have srcsRead : [sv].mapM (FullBeam.Src.read s.frame.regs) = some [.matchCtx address] := by
    rw [List.mapM_cons, value]; rfl
  have sourceEval := get_all_eval runtime s.currentModule unit live
  have opcode : p.ins.opcode = 119#u16 := UScalar.eq_of_val_eq (by rw [p.opcode]; rfl)
  by_cases divides : ctx.remaining % max 1 unit = 0
  · -- the test passes: the tail read on the continuation returns the source's result
    rw [if_pos divides] at sourceEval
    have holds : (ctx.remaining % max 1 word.val == 0) = true := by rw [unitVal]; simpa using divides
    rw [holds] at testEval
    obtain ⟨testRow, yes, no, _, lowered, testAt, branchAt, rawTerm, ⟨newYes, newYesRank, yesShape⟩, _⟩ :=
      LiftB0Test.guard_target p.site projected unique fits p.stopAt p.within dispatch moved contNe done.grows
        closedAt appended noEdge contAt
    subst yesShape
    have testReady : lifted.fetch ready.frame.point = some testRow := by rw [done.point]; exact testAt
    have branchReady : lifted.fetch ready.advance.frame.point = some (.reference (.control
        (.condBr (CoreToFullSsa.operand p.site.entry.params.val cond)
          ⟨CoreToFullSsa.blockPc p.site.fn p.site.base newYes.val, []⟩ no))) := by
      show lifted.fetch { ready.frame.point with pc := ready.frame.point.pc + 1 } = _
      rw [done.point]; exact branchAt
    let flagged : State World := ready.advance.withRegs
      (ready.frame.regs.write (CoreToFullSsa.slot p.site.entry.params.val cond) (.bool true))
    have testStep : LiftBranchTrace.Prefix runtime lifted ready flagged [] :=
      .primitive testReady (lowers testRow lowered) testRead testEval (by rfl)
    have flagRead : (CoreToFullSsa.operand p.site.entry.params.val cond).read flagged.frame.regs =
        some (.bool true) := by
      show (ready.frame.regs.write (CoreToFullSsa.slot p.site.entry.params.val cond) (.bool true))
        (CoreToFullSsa.slot p.site.entry.params.val cond) = some (.bool true)
      unfold RegFile.write
      rw [if_pos rfl]
    have branched := LiftBranchTrace.branch_execution (runtime := runtime) (program := lifted) (s := flagged)
      (passes := true) branchReady flagRead
    obtain ⟨_, entered, branchStep, enteredFrame, _⟩ :=
      LiftBranchTrace.edge_execution (writes := []) (by rfl) (branched.trans (by rfl :
        FullSsa.execEdge runtime flagged (if true then _ else no) =
          FullSsa.execEdge runtime flagged ⟨CoreToFullSsa.blockPc p.site.fn p.site.base newYes.val, []⟩))
    obtain ⟨dense, _, count, denseRank, _, header, rows, place⟩ :=
      p.site.grown_row_reached projected unique fits p.stopAt p.within dispatch moved contAt
        (p.site.branch_reached rawTerm).1
    have sameNumber : newYes.val = dense.val := newYesRank.trans denseRank.symm
    have modAt : ready.frame.point.modAtom = p.site.fn.mod_atom.val := by rw [done.point, p.site.targetPc]
    have enteredAt : entered.frame = { flagged.frame with
        point := ⟨p.site.fn.mod_atom.val, CoreToFullSsa.blockPc p.site.fn p.site.base dense.val⟩ } := by
      rw [enteredFrame, ← sameNumber, ← modAt]
      rfl
    have path : LandingPrefixAt lifted entered.frame { flagged.frame with
        point := ⟨p.site.fn.mod_atom.val, CoreToFullSsa.blockPc p.site.fn p.site.base dense.val + count⟩ } count := by
      rw [enteredAt]; exact header flagged.frame
    obtain ⟨_, arrived, whole, arrivedFrame, _, _⟩ :=
      prefix_landing ((readPrefix.append testStep).append branchStep) path
    -- the tail row
    obtain ⟨tailBody, tailLowered, tailAt⟩ := rows 0 (.Prim tailDsts .BsGetTail (oneValue v) none)
      (by show tailInstrs.val[0]? = _; rw [tailOnly]; rfl) rfl
    have tailLowers : lifted.lowerInstr (.ofProgram core) p.site.fn p.site.base p.site.entry.params.val
        (.Prim tailDsts .BsGetTail (oneValue v) none) (CoreToFullSsa.programLink core real.funTable) =
        some (.reference (.prim ⟨.bsGetTail, (oneValue v).val.map (CoreToFullSsa.operand p.site.entry.params.val),
          tailDsts.val.map (CoreToFullSsa.slot p.site.entry.params.val), none⟩)) :=
      LiftSsaExt.Program.lower_reference rfl rfl
    rw [tailLowers] at tailLowered
    obtain rfl := Option.some.inj tailLowered
    have targetAt : lifted.fetch arrived.frame.point =
        some (.reference (.prim ⟨.bsGetTail, [CoreToFullSsa.operand p.site.entry.params.val v],
          [CoreToFullSsa.slot p.site.entry.params.val d], none⟩)) := by
      rw [tailDstsVal] at tailAt
      rw [arrivedFrame]; exact tailAt
    have apart : CoreToFullSsa.slot p.site.entry.params.val cond ≠ CoreToFullSsa.slot p.site.entry.params.val v := by
      intro same
      have number := congrArg (fun id : ssa.ValId => id.val) (CoreToFullSsa.slot_injective _ same)
      have small := grows.named
      simp only at number
      omega
    have contextRead : (CoreToFullSsa.operand p.site.entry.params.val v).read arrived.frame.regs =
        some (.matchCtx address) := by
      rw [arrivedFrame]
      show (ready.frame.regs.write (CoreToFullSsa.slot p.site.entry.params.val cond) (.bool true))
        (CoreToFullSsa.slot p.site.entry.params.val v) = some (.matchCtx address)
      unfold RegFile.write
      rw [if_neg apart]
      exact subjectRead
    have liveArrived : arrived.process.heap[address]? = some ctx := by rw [whole.process]; exact liveT
    have tailEval : (LiftSsaExt.Primitive.reference .bsGetTail).eval runtime arrived.currentModule arrived.process
        [.matchCtx address] = .values [.bitstring ⟨ctx.slice.bits.drop ctx.position⟩] arrived.process [] := by
      simp only [LiftSsaExt.Primitive.eval]
      exact get_tail_eval runtime arrived.currentModule liveArrived
    -- the next bytecode
    have liftSame : dst.liftSlot emitted = dst.liftSlot p.site.state := by
      cases dst <;> simp only [LiftFrame.Register.liftSlot, emittedLay]
    have layR : readState.lay = p.site.state.lay := first.fields.2.1
    have liftSameR : dst.liftSlot readState = dst.liftSlot p.site.state := by
      cases dst <;> simp only [LiftFrame.Register.liftSlot, layR]
    have rangeE : dst.inRange emitted := by
      cases dst <;> simpa only [LiftFrame.Register.inRange, emittedLay] using dstRange
    have rangeR : dst.inRange readState := by
      cases dst <;> simpa only [LiftFrame.Register.inRange, layR] using dstRange
    have aliasR : dst.unaliased readState := by
      cases dst <;> simpa only [LiftFrame.Register.unaliased, layR] using aliasFree
    have sizedR : LiftFrame.RegistersSized readState := by
      have w := p.site.registerWidth
      unfold LiftFrame.RegistersSized at w ⊢
      rw [first.fields.1, layR]; exact w
    have sizedE : LiftFrame.RegistersSized emitted := by
      have w := sizedR
      unfold LiftFrame.RegistersSized at w ⊢
      rw [emittedRegs, emittedLay, ← layR]; exact w
    obtain ⟨_, writeRegs⟩ := LiftF0Sites.write_register rangeE sizedE writeRun
    have written : after.regs.val = readState.regs.val.set (dst.liftSlot readState) (some d) := by
      rw [writeRegs, emittedRegs, liftSame, liftSameR]
    have kept : LiftFrame.RegistersAgree readState p.site.entry.params.val s.frame.regs arrived.frame.regs := by
      rw [arrivedFrame]
      exact LiftNifStart.registers_write_unbound done.registers done.below (le_of_eq condNum.symm) (.bool true)
    have newer : readState.val_types.val.length ≤ d.val := by
      rw [dVal, testedTypes, List.length_append]; omega
    have registers := LiftPrimDispatchSites.registers_write_fresh
      (value := .bitstring ⟨ctx.slice.bits.drop ctx.position⟩) rangeR aliasR (layoutA.trans layR.symm) written sizedR
      done.below newer kept
    have sizedA : LiftFrame.RegistersSized after :=
      LiftPrimDispatchSites.registers_sized_write sizedR (layoutA.trans layR.symm) (by rw [written, List.length_set])
    have handlers := LiftPrimDispatchSites.handlers_advance
      (sourceRegs := s.frame.regs.write dst.beamSlot (.bitstring ⟨ctx.slice.bits.drop ctx.position⟩))
      (targetRegs := arrived.frame.regs.write (CoreToFullSsa.slot p.site.entry.params.val d)
        (.bitstring ⟨ctx.slice.bits.drop ctx.position⟩))
      (LiftB0MapSite.handlers_of_same p.site.handlers whole.handlers whole.caught) stackA
    have stands := place
      (s' := (s.advance.withRegs
        (s.frame.regs.write dst.beamSlot (.bitstring ⟨ctx.slice.bits.drop ctx.position⟩))).frame)
      (u := (arrived.advance.withRegs (arrived.frame.regs.write (CoreToFullSsa.slot p.site.entry.params.val d)
        (.bitstring ⟨ctx.slice.bits.drop ctx.position⟩))).frame)
      (fun next step => by rw [step, skipZero]; exact nextPc) p.site.sourceMod registers sizedA handlers
    have behind : arrived.advance.frame.point = ⟨p.site.fn.mod_atom.val,
        CoreToFullSsa.blockPc p.site.fn p.site.base dense.val + count + tailInstrs.val.length⟩ := by
      show { arrived.frame.point with pc := arrived.frame.point.pc + 1 } = _
      rw [arrivedFrame, tailOnly]
      rfl
    have placed : FrameSite core
        (s.advance.withRegs (s.frame.regs.write dst.beamSlot (.bitstring ⟨ctx.slice.bits.drop ctx.position⟩))).frame
        (arrived.advance.withRegs (arrived.frame.regs.write (CoreToFullSsa.slot p.site.entry.params.val d)
          (.bitstring ⟨ctx.slice.bits.drop ctx.position⟩))).frame := by
      change FrameSite core _ { (arrived.advance.withRegs _).frame with point := ⟨p.site.fn.mod_atom.val,
        CoreToFullSsa.blockPc p.site.fn p.site.base dense.val + count + tailInstrs.val.length⟩ } at stands
      rw [← behind] at stands
      exact stands
    have processes : ({ s.process with reds := 0 } : Process World) = { arrived.process with reds := 0 } := by
      rw [whole.process]; exact p.agree.process
    exact ⟨_, .placed p.site (.fallibleValues fetched srcsRead sourceEval rfl whole targetAt
      (.inl ⟨none, .reference _ _ _ _⟩) (by simp [contextRead]) tailEval rfl processes
      (by simp [FullSsa.bindResults]) placed)⟩
  · -- the test fails: both sides enter the label
    rw [if_neg divides] at sourceEval
    have misses : (ctx.remaining % max 1 word.val == 0) = false := by rw [unitVal]; simpa using divides
    rw [misses] at testEval
    have sourceStep : LiftGuard.sourceStep runtime folded s = jump runtime s pc := by
      have nilPrepend : ∀ x : TracedStep (State World), x.prepend [] = x := fun x => by cases x <;> rfl
      rw [LiftGuard.source_fetch_reference runtime folded s fetched]
      simp [FullBeam.exec, value, sourceEval, nilPrepend]
    exact LiftB0Arms.guard_fail_arm (terms := [.matchCtx address]) p.site projected unique fits p.stopAt p.within
      p.found (by rw [opcode]; decide) (by rw [opcode]; decide) dispatch edgeArgsRead p.setting p.shape.codeFits
      named' numbered' present (LiftB0Arms.edge_args_congr regs params edge) listed failPc readPrefix done
      (fun a small => grows.kept a small) first.types.length_le condNum appended noEdge closedAt contVal moved contAt
      lowers testRead testEval sourceStep (fun same => by rw [readPrefix.process]; exact same)

/-- **`bs_get_binary2` with the literal size `all`** (119). -/
theorem get_binary_all (p : PlacedAt runtime core real lifted folded entry s t 119 instruction)
    (family : instrFamily instruction = .binary) {sizeArg : beam.BeamArg} (sizeAt : p.ins.args.val[3]? = some sizeArg)
    (isAll : atomName p.site.context.module sizeArg = some "all")
    {events : Trace} {s' : State World} (moves : LiftGuard.sourceStep runtime folded s = .next events s') :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  obtain ⟨f, l, rfl, low, restEq, _⟩ := binary_lowered p.lowered family
  obtain ⟨fail, ms, live, sizeArg', unit, flagsArg, dstArg, sv, d, fl, args, msDec, dDec, target, -, form⟩ :=
    lower_get_binary p.opcode low
  obtain rfl : sizeArg' = sizeArg := by
    rw [args] at sizeAt
    exact Option.some.inj sizeAt
  rcases form with ⟨-, single⟩ | ⟨notAll, -⟩
  swap
  · exact absurd isAll notAll
  obtain ⟨rfl, rfl⟩ := List.cons.inj single
  have opcode : p.ins.opcode = 119#u16 := UScalar.eq_of_val_eq (by rw [p.opcode]; rfl)
  -- the source's operands
  obtain ⟨label, rfl, failCase⟩ := failTarget_cases target
  obtain ⟨-, xNarrow, -⟩ := LiftCleanEntry.placed_layout p.setting p.shape.toPlainBytecode p.site
  obtain ⟨dst, names, rfl, dstRange, aliasFree⟩ :=
    dst_of_register dDec xNarrow (p.below dstArg (by simp [args]))
  obtain ⟨x, value⟩ := read_one p.fetched (ne_stuck_of_next moves)
  have srcsRead : [sv].mapM (FullBeam.Src.read s.frame.regs) = some [x] := by
    rw [List.mapM_cons, value]; rfl
  obtain ⟨address, ctx, rfl, alive⟩ :=
    get_all_live (LiftRecordFamily.not_malformed_of_step_at p.fetched srcsRead (ne_stuck_of_next moves))
  -- the lifter's steps
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  obtain ⟨run, skipZero⟩ := bitstring_dispatch_parts (kind := .getFixed .binary) p.found opcode dispatch
  simp only [bitstringBody] at run
  unfold binaryBitField at run
  obtain ⟨sizeRead, sAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 3#usize) (x := sizeArg') (by simp [args])).symm.trans sAt)
  obtain ⟨sizeName, named, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [all_atom_name p.site.sameModule isAll named, bind_ok, if_pos rfl] at run
  obtain ⟨⟨⟩, last, allRun, finished⟩ := LiftLiteral.lift_continue_success run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
  rw [binary_all_eq] at allRun
  obtain ⟨container, unitArg, v, readState, unitWord, cAt, readRun, uAt, unitRun, cases⟩ := all_parts allRun
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 1#usize) (x := ms) (by simp [args])).symm.trans cAt)
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 4#usize) (x := .Unsigned unit) (by simp [args])).symm.trans uAt)
  obtain rfl : unit = unitWord := by
    simp only [BeamcCore.Lift.ssa.lift.uval] at unitRun
    exact Result.ok_injective unitRun
  have unitVal : (UScalar.cast .U32 unit : U32).val = unit.val := by
    have small := decoded_unit real p.inModule p.inCode (.inr opcode) unit (by simp [args])
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
  have msRange := p.inRange (arg := ms) (by simp [args])
  have argD := arg_at (ins := p.ins) (k := 6#usize) (x := dstArg) (by simp [args])
  rcases cases with ⟨small, body⟩ | ⟨_, failure, label', tested, fAt, labelAt, testRun, body⟩
  · -- the unit 1: the tail alone
    have atMostOne : unit.val ≤ 1 := by
      rw [← unitVal]
      scalar_tac
    have divides : ctx.remaining % max 1 unit.val = 0 := by
      rw [Nat.max_eq_left atMostOne]; exact Nat.mod_one _
    refine (LiftFreeSite.free_prim_site p.setting p.site p.stopAt p.within dispatch skipZero
      (read_mono readRun p.site.active) argD names body dstRange aliasFree
      (fun dsts => LiftSsaExt.Program.lower_reference rfl rfl) p.fetched srcsRead
      ((get_all_eval runtime s.currentModule unit.val alive).trans (if_pos divides))
      (fun q same => ⟨q, get_tail_eval runtime s.currentModule (by rw [← heap_of_same same]; exact alive), same⟩)
      (fun row at_ later types lits => ?_) (p.next restEq) p.agree.process).continuing
    obtain ⟨ready, events, setup, done, read, _⟩ := context_reads p.setting p.site p.linked readRun msRange msDec
      value row at_ later types lits
    exact ⟨ready, events, setup, done, read⟩
  · -- a larger unit: the test, then the tail
    obtain rfl := Result.ok_injective
      ((arg_at (ins := p.ins) (k := 0#usize) (x := .Label label) (by simp [args])).symm.trans fAt)
    have labelOf : BeamcCore.Lift.ssa.lift.label_of (.Label label) = ok label := by
      simp [BeamcCore.Lift.ssa.lift.label_of]
    obtain rfl := Result.ok_injective (labelOf.symm.trans labelAt)
    have nonzero := test_fail_nonzero testRun
    obtain ⟨pc, rfl, failPc⟩ : ∃ pc, fl = some pc ∧ p.site.context.pc label.val = some pc := by
      rcases failCase with ⟨zero, _⟩ | ⟨_, at_⟩
      · exact absurd zero nonzero
      · exact at_
    exact all_tested_site p dispatch skipZero readRun msRange testRun argD body names dstRange aliasFree
      (fun st e0 ran => fixed_edges p.found (.inr opcode) ran (by simp [args]) nonzero) unitVal msDec value alive
      failPc p.fetched (p.next restEq)

/-- **`bs_get_binary2`** (119). -/
theorem get_binary_opcode : OpcodeSites .binary 119 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  by_cases isAll : ∃ sizeArg, p.ins.args.val[3]? = some sizeArg ∧
      atomName p.site.context.module sizeArg = some "all"
  · obtain ⟨sizeArg, sizeAt, all⟩ := isAll
    exact get_binary_all p family sizeAt all moves
  · exact get_binary_sized p family (fun sizeArg sizeAt all => isAll ⟨sizeArg, sizeAt, all⟩) moves

end BeamcProofs.Top.LiftBitAllSite
