import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftB0TypeTests
import BeamcProofs.Top.LiftBitDecode
import BeamcProofs.Top.LiftBitReadPrims
import BeamcProofs.Top.LiftOpcodeSites
import BeamcProofs.Top.LiftHop.BsMatchDispatch
import BeamcProofs.Frontend.DecodeShapeOps

/-! # The match-context tests, by opcode (G4 `binary`)

* `test_tail_opcode`: `bs_test_tail2` (121). The lifted row is the raw-Boolean `bsTestTail`; the source's
  `bsEnsure` is defined on a live context only, where both answer alike.
* `test_unit_opcode`: `bs_test_unit` (131). OTP 29 does not load it and the decoder refuses it, so no placed
  instruction has this opcode.
-/

namespace BeamcProofs.Top.LiftBitTests

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftLiteral (bitstringOpcode)
open BeamcProofs.Sim.BeamToSsa.LiftSelectEdges
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftExecOutcome
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftBitDecode
open BeamcProofs.Top.LiftRecordFamilySites (failTarget_cases arg_at read_one)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

open private primitiveBlock continuation_none from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open private bitstringBody testBitSize readBitOperand bitstring_dispatch_parts
  from BeamcProofs.Sim.BeamToSsa.LiftRelocBitstring

set_option maxHeartbeats 2000000

/-- The parts of `bs_test_tail2`: the context read and the test. -/
theorem test_tail_parts {st after : FnLift} {input : LiftInput} {operands : Slice beam.BeamArg} {index : Usize}
    (run : bitstringBody (.testSize false) st input operands index = ok (.Ok (), after)) :
    ∃ (container widthArg failure : beam.BeamArg) (v : ssa.ValId) (ready : FnLift) (width : U64) (label : U32),
      Slice.index_usize operands 1#usize = ok container ∧
      Slice.index_usize operands 2#usize = ok widthArg ∧
      Slice.index_usize operands 0#usize = ok failure ∧
      FnLift.read st input container index = ok (.Ok v, ready) ∧
      BeamcCore.Lift.ssa.lift.uval widthArg = ok width ∧
      BeamcCore.Lift.ssa.lift.label_of failure = ok label ∧
      FnLift.test ready input (.BsTestTail width) (LiftGuard.singletonArgument v) label index =
        ok (.Ok (), after) := by
  simp only [bitstringBody] at run
  unfold testBitSize at run
  obtain ⟨v, ready, readRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold readBitOperand at readRun
  obtain ⟨container, cAt, readRun⟩ := (bind_eq_ok _ _ _).mp readRun
  obtain ⟨widthArg, wAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨width, widthVal, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [Bool.false_eq_true, ite_false] at run
  unfold LiftLiteral.finishGuard at run
  obtain ⟨failure, fAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨label, labelAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨⟩, last, tested, run⟩ := LiftLiteral.lift_continue_success run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨container, widthArg, failure, v, ready, width, label, cAt, wAt, fAt, readRun, widthVal, labelAt, tested⟩

/-- The linked row of `bs_test_tail2`: the tail test with a raw-Boolean result. -/
theorem test_tail_body {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : Option CoreToFullSsa.FunIndexTable} {cond context : ssa.ValId}
    {width : U64} {instruction : ssa.SsaInstr} {body : LiftSsaExt.Block}
    (made : ssa.lift.result_primitive cond (.BsTestTail width) (LiftGuard.singletonArgument context) none =
      ok instruction)
    (condType : f.val_types.val[cond.val]? = some .Bool)
    (lowered : program.lowerInstr (.ofProgram core) f base entry instruction
      (CoreToFullSsa.programLink core link) = some body) :
    LiftSsaExt.PrimitiveBlock (.bsTestTail width.val) [CoreToFullSsa.operand entry context]
      [CoreToFullSsa.slot entry cond] none body := by
  obtain ⟨dsts, rfl, outputs⟩ := LiftControl.result_primitive_spec made
  have argsVal : (LiftGuard.singletonArgument context).val = [context] := by
    simp [LiftGuard.singletonArgument, alloc.slice.Slice.into_vec, alloc.vec.Vec.val]
  cases program with
  | reference old =>
    simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  | extended tables code =>
    simp only [LiftSsaExt.Program.lowerInstr] at lowered
    simp [LiftSsaExt.instr, LiftSsaExt.callEdge, primitiveBlock, CoreToFullSsa.instr, CoreToFullSsa.prim,
      LiftSsaExt.primitiveWithOperands, LiftSsaExt.prim, outputs, continuation_none, argsVal,
      CoreToFullSsa.boxedFor, condType] at lowered
    subst lowered
    exact .extended _ _ _ _

/-- The `effect_of` of `bs_test_tail2` lists its failure label. -/
theorem test_tail_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (opcode : ins.opcode = 121#u16)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of s input j = ok (.Ok e0))
    {a : beam.BeamArg} {label : U32} (failArg : ins.args.val[0]? = some a)
    (labelOf : BeamcCore.Lift.ssa.lift.label_of a = ok label) : label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [opcode] at run
  reduce_at run
  obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨target, targetRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v, push, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e1, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
  refine LiftB0Arms.pushed_label a0At targetRun push ?_ failArg labelOf
  unfold FnLift.effect_of_loop43 at loopRun
  exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by
    dsimp only at h; unfold FnLift.effect_of_loop43.body at h; exact h)) loopRun

/-- The source step of `bs_test_tail2` on a live context. -/
theorem test_tail_source_step {World : Type} (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (s : State World) {src : FullBeam.Src} {width failure address : Nat} {ctx : MatchCtx}
    (fetched : source.fetch s.frame.point =
      some (.reference (.exec (.bsEnsure width none) [src] [] (some failure))))
    (read : src.read s.frame.regs = some (.matchCtx address)) (live : s.process.heap[address]? = some ctx) :
    LiftGuard.sourceStep runtime source s =
      if ctx.remaining == width then .next [] s.advance else jump runtime s failure := by
  have nilPrepend : ∀ x : TracedStep (State World), x.prepend [] = x := fun x => by cases x <;> rfl
  have eval := (LiftBsMatch.ensureExactly_live runtime s.currentModule (width := width) live).2
  rw [LiftGuard.source_fetch_reference runtime source s fetched]
  cases h : ctx.remaining == width <;> rw [h] at eval <;>
    simp [FullBeam.exec, read, eval, RegFile.writeMany, nilPrepend, State.withRegs, State.advance, State.atPc]

/-- **`bs_test_tail2`** (121). -/
theorem test_tail_opcode : OpcodeSites .binary 121 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨f, l, rfl, low, restEq, _⟩ := binary_lowered p.lowered family
  obtain ⟨fail, ms, width, sv, fl, args, src, target, single⟩ := lower_test_tail p.opcode low
  obtain ⟨rfl, rfl⟩ := List.cons.inj single
  obtain ⟨label, rfl, failCase⟩ := failTarget_cases target
  have opcode : p.ins.opcode = 121#u16 := UScalar.eq_of_val_eq (by rw [p.opcode]; rfl)
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  obtain ⟨run, skipZero⟩ := bitstring_dispatch_parts (kind := .testSize false) p.found
    (opcode.trans (by simp [bitstringOpcode])) dispatch
  obtain ⟨container, widthArg, failure, v, ready, word, label', cAt, wAt, fAt, readRun, wordRun, labelAt, tested⟩ :=
    test_tail_parts run
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 1#usize) (x := ms) (by simp [args])).symm.trans cAt)
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 2#usize) (x := .Unsigned width) (by simp [args])).symm.trans wAt)
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 0#usize) (x := .Label label) (by simp [args])).symm.trans fAt)
  have labelOf : BeamcCore.Lift.ssa.lift.label_of (.Label label) = ok label := by
    simp [BeamcCore.Lift.ssa.lift.label_of]
  obtain rfl := Result.ok_injective (labelOf.symm.trans labelAt)
  obtain rfl : width = word := by
    simp only [BeamcCore.Lift.ssa.lift.uval] at wordRun
    exact Result.ok_injective wordRun
  have nonzero := test_fail_nonzero tested
  obtain ⟨pc, rfl, failPc⟩ : ∃ pc, fl = some pc ∧ p.site.context.pc label.val = some pc := by
    rcases failCase with ⟨zero, _⟩ | ⟨_, at_⟩
    · exact absurd zero nonzero
    · exact at_
  obtain ⟨x, read⟩ := read_one p.fetched (ne_stuck_of_next moves)
  obtain ⟨address, ctx, rfl, live⟩ := LiftBsMatch.bsEnsure_live_of runtime s.currentModule
    (LiftRecordFamily.not_malformed_of_step_at (values := [x]) p.fetched (by simp [read]) (ne_stuck_of_next moves))
  have liveT : t.process.heap[address]? = some ctx := by
    rw [← LiftBitReadPrims.heap_of_same p.agree.process]; exact live
  exact LiftB0TypeTests.read_test_site p.site p.setting.links (uniqueIds core real) p.site.lifted.rows p.stopAt
    p.within p.found (by rw [opcode]; decide) (by rw [opcode]; decide) dispatch skipZero readRun tested
    (fun st e0 ran => test_tail_edges p.found opcode ran (by simp [args]) labelOf) p.linked
    (p.inRange (by rw [args]; simp)) src read (P := .bsTestTail width.val) (passes := ctx.remaining == width.val)
    (sourceProcess := s.process) (targetProcess := fun reds => { t.process with reds })
    (fun _ _ made condType _ lowered => test_tail_body made condType lowered)
    (fun caller reds => (LiftBinaryEvalAgree.bsTestTail_agree runtime caller
      (process := { t.process with reds := reds }) liveT).1)
    (test_tail_source_step runtime folded s p.fetched read live)
    (fun reds same => by simp only [ite_self]; exact same) (p.next restEq) edgeArgsRead p.setting
    p.shape.codeFits failPc

/-! ## `bs_test_unit` is not loadable -/

set_option maxRecDepth 4096 in
/-- `bs_test_unit` is obsolete in OTP 29's opcode table. -/
theorem opInfo_131 :
    beam.opcodes.op_info 131#u32 = ok (some
      { «name» := toStr "bs_test_unit", arity := 3#u8, spec := toStr "LSU", obsolete := true }) := by
  have cast : (UScalar.cast .Usize 131#u32 : Usize) = 131#usize := by apply UScalar.eq_of_val_eq; simp
  have read : Array.index_usize beam.opcodes.OPCODES 131#usize = ok
      { «name» := toStr "bs_test_unit", arity := 3#u8, spec := toStr "LSU", obsolete := true } := by
    unfold beam.opcodes.OPCODES; rfl
  rw [beam.opcodes.op_info, if_neg (by scalar_tac), if_neg (by rw [beam.opcodes.MAX_GENERIC_OPCODE]; scalar_tac),
    cast]
  change Aeneas.Std.bind (ok 131#usize) _ = _
  rw [bind_ok, read, bind_ok]

/-- The decoder refuses an instruction whose opcode is obsolete. -/
theorem check_not_obsolete {m : beam.BeamModule} {defined : Slice Bool} {ins : beam.BeamInstr}
    {info : beam.opcodes.OpInfo} (h : beam.validate.check_instr_operands m defined ins = ok (.Ok ()))
    (known : beam.opcodes.op_info (UScalar.cast .U32 ins.opcode) = ok (some info)) : info.obsolete = false := by
  unfold beam.validate.check_instr_operands at h
  obtain ⟨i, hi, h⟩ := (Frontend.bind_tc_ok_iff _ _ _).mp h
  have same : i = UScalar.cast .U32 ins.opcode := (Result.ok_injective hi).symm
  subst same
  obtain ⟨o, ho, h⟩ := (Frontend.bind_tc_ok_iff _ _ _).mp h
  have found : o = some info := Result.ok_injective (ho.symm.trans known)
  subst found
  cases loadable : info.obsolete with
  | false => rfl
  | true =>
    exfalso
    simp only [loadable, reduceIte] at h
    obtain ⟨_, _, h⟩ := (Frontend.bind_tc_ok_iff _ _ _).mp h
    obtain ⟨_, _, h⟩ := (Frontend.bind_tc_ok_iff _ _ _).mp h
    cases Result.ok_injective h

/-- **`bs_test_unit`** (131): the decoder refuses it, so no placed instruction has this opcode. -/
theorem test_unit_opcode : OpcodeSites .binary 131 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  exfalso
  obtain ⟨_, _, checked⟩ := DecoderFacts.decoded_checked real p.inModule p.inCode
  have word : UScalar.cast .U32 p.ins.opcode = 131#u32 := by
    have opcode : p.ins.opcode = 131#u16 := UScalar.eq_of_val_eq (by rw [p.opcode]; rfl)
    rw [opcode]
    apply UScalar.eq_of_val_eq
    simp
  have := check_not_obsolete checked (by rw [word]; exact opInfo_131)
  cases this

end BeamcProofs.Top.LiftBitTests
