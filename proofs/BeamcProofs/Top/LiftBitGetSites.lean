import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftBitDecode
import BeamcProofs.Top.LiftBitFloatSite
import BeamcProofs.Top.LiftTestOpcodes

/-! # The integer and sized binary reads, and `bs_start_match3` (G4 `binary`)

`get_integer_opcode` (117), `start_match_opcode` (166), and `get_binary_sized` (119 with a size operand). The
reads move the cursor of the match context and `bs_start_match3` makes a new context, so they change the
process; on two processes that differ in the reduction count only they answer alike (`consume_agree`,
`start_match_agree`). The failure label may be `0`: then a failure raises (`fail_prim_site_process`).
-/

namespace BeamcProofs.Top.LiftBitGetSites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftLiteral (bitstringOpcode oneValue twoValues)
open BeamcProofs.Sim.BeamToSsa.LiftSelectEdges
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftExecOutcome
open BeamcProofs.Top.LiftReadPrefix
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftBitDecode
open BeamcProofs.Top.LiftRecordFamily (OutcomeAgree)
open BeamcProofs.Top.LiftBitReadSites (continue_intro context_reads flags_decoded)
open BeamcProofs.Top.LiftBitFloatSite (two_reads argInRange_of_lay)
open BeamcProofs.Top.LiftBitReadPrims (heap_of_same set_heap_same)
open BeamcProofs.Top.LiftRecordFamilySites (dst_of_register arg_at failTarget_cases read_one)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

open private bitsFlags atomName from BeamcProofs.Frontend.DecodeInstructions
open private primitiveBlock getInteger from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open private consume getCtx evalIndependent from BeamcProofs.Spec.FullPrim
open private fixedBsKind bitstringBody fixedBitField fixedBitBody binaryBitField readBitOperand bitFieldEnd
  emitBitPrimitive startBitMatch startBitOperands startWithValue bitstring_dispatch_parts
  from BeamcProofs.Sim.BeamToSsa.LiftRelocBitstring

set_option maxHeartbeats 2000000

variable {World : Type}

/-! ## The primitives on two processes -/

/-- A read of a computed width depends on the process through its heap alone. -/
theorem consume_agree {n : Nat} {p q : Process World} (same : { p with reds := 0 } = { q with reds := 0 })
    (ref : FullVal) (width : MatchCtx → Option Nat) (read : BitSlice → List FullVal)
    (count : ∀ bits, (read bits).length = n) :
    OutcomeAgree n (consume p ref width read) (consume q ref width read) := by
  have ctxSame : getCtx q ref = getCtx p ref := by
    cases ref <;> simp [getCtx, heap_of_same same]
  unfold consume
  rw [ctxSame]
  cases getCtx p ref with
  | none => exact .failed _ _ _ same
  | some pair =>
    obtain ⟨address, ctx⟩ := pair
    dsimp only
    cases (width ctx).bind ctx.take with
    | none => exact .failed _ _ _ same
    | some result => exact .values _ _ _ (count _) (set_heap_same same address result.2)

/-- A read that fails keeps the process. -/
theorem consume_keeps {q proc : Process World} {ref : FullVal} {width : MatchCtx → Option Nat}
    {read : BitSlice → List FullVal} {exc : Exception} {trace : Trace}
    (run : consume q ref width read = .failed exc proc trace) : proc = q := by
  unfold consume at run
  cases found : getCtx q ref with
  | none => rw [found] at run; cases run; rfl
  | some pair =>
    obtain ⟨address, ctx⟩ := pair
    rw [found] at run
    dsimp only at run
    cases taken : (width ctx).bind ctx.take with
    | none => rw [taken] at run; cases run; rfl
    | some result => rw [taken] at run; cases run

theorem get_integer_agree (runtime : Runtime World) (caller unit : Nat) (endian : Endian) (signed : Bool)
    (ref size : FullVal) {p q : Process World} (same : { p with reds := 0 } = { q with reds := 0 }) :
    OutcomeAgree 1 ((Prim.bsGetInteger unit endian signed).eval runtime caller p [ref, size])
      ((Prim.bsGetInteger unit endian signed).eval runtime caller q [ref, size]) := by
  simp only [Prim.eval, evalIndependent]
  exact consume_agree same ref _ _ fun _ => rfl

theorem get_integer_keeps {runtime : Runtime World} {caller unit : Nat} {endian : Endian} {signed : Bool}
    {ref size : FullVal} (q : Process World) (exc : Exception) (proc : Process World) (trace : Trace)
    (run : (Prim.bsGetInteger unit endian signed).eval runtime caller q [ref, size] = .failed exc proc trace) :
    proc = q := by
  simp only [Prim.eval, evalIndependent] at run
  exact consume_keeps run

theorem get_binary_agree (runtime : Runtime World) (caller unit : Nat) (ref size : FullVal) {p q : Process World}
    (same : { p with reds := 0 } = { q with reds := 0 }) :
    OutcomeAgree 1 ((Prim.bsGetBinary unit).eval runtime caller p [ref, size])
      ((Prim.bsGetBinary unit).eval runtime caller q [ref, size]) := by
  simp only [Prim.eval, evalIndependent]
  exact consume_agree same ref _ _ fun _ => rfl

theorem get_binary_keeps {runtime : Runtime World} {caller unit : Nat} {ref size : FullVal} (q : Process World)
    (exc : Exception) (proc : Process World) (trace : Trace)
    (run : (Prim.bsGetBinary unit).eval runtime caller q [ref, size] = .failed exc proc trace) : proc = q := by
  simp only [Prim.eval, evalIndependent] at run
  exact consume_keeps run

/-- `bs_start_match` makes the same context on both sides, or keeps a live one. -/
theorem start_match_agree (runtime : Runtime World) (caller : Nat) (value : FullVal) {p q : Process World}
    (same : { p with reds := 0 } = { q with reds := 0 }) :
    OutcomeAgree 1 (Prim.bsStartMatch.eval runtime caller p [value])
      (Prim.bsStartMatch.eval runtime caller q [value]) := by
  have heaps := heap_of_same same
  have ctxSame : getCtx q value = getCtx p value := by
    cases value <;> simp [getCtx, heaps]
  cases value
  case bitstring slice =>
    simp only [Prim.eval, evalIndependent]
    rw [← heaps]
    exact .values _ _ _ rfl
      (congrArg (fun r : Process World => { r with heap := p.heap.push ⟨slice, 0⟩ }) same)
  all_goals
    simp only [Prim.eval, evalIndependent]
    rw [ctxSame]
    split
    · exact .values _ _ _ rfl same
    · exact .failed _ _ _ same

theorem start_match_keeps {runtime : Runtime World} {caller : Nat} {value : FullVal} (q : Process World)
    (exc : Exception) (proc : Process World) (trace : Trace)
    (run : Prim.bsStartMatch.eval runtime caller q [value] = .failed exc proc trace) : proc = q := by
  cases value
  case bitstring slice =>
    simp only [Prim.eval, evalIndependent] at run
    cases run
  all_goals
    simp only [Prim.eval, evalIndependent] at run
    split at run <;> cases run
    rfl

/-! ## The linked rows -/

/-- The row of `op` lowers to the reference primitive `sop`: without an edge the ordinary row, on an edge to a
handler landing the caught row, on a plain label edge the row with that failure block. -/
def RowsTo (program : LiftSsaExt.Program) (core : ssa.SsaProgram) (f : ssa.SsaFunction) (base : Nat)
    (entry : List ssa.ValId) (link : Option CoreToFullSsa.FunIndexTable) (op : ssa.PrimOp) (sop : Prim) : Prop :=
  ∀ argsV dsts : alloc.vec.Vec ssa.ValId,
    (∀ (fail : Option ssa.BlockId) (rowBody : LiftSsaExt.Block),
      program.lowerInstr (.ofProgram core) f base entry (.Prim dsts op argsV fail)
        (CoreToFullSsa.programLink core link) = some rowBody →
      (fail = none → LiftSsaExt.PrimitiveBlock (.reference sop) (argsV.val.map (CoreToFullSsa.operand entry))
        (dsts.val.map (CoreToFullSsa.slot entry)) none rowBody) ∧
      (∀ edge handler, fail = some edge → LiftSsaExt.exceptionTarget f base edge = some handler →
        rowBody = .caughtPrimitive (.reference sop) (argsV.val.map (CoreToFullSsa.operand entry))
          (dsts.val.map (CoreToFullSsa.slot entry)) handler)) ∧
    (∀ (new : U32) (row : ssa.SsaBlock) (rowBody : LiftSsaExt.Block),
      f.blocks.val[new.val]? = some row → row.params.val = [] → LiftSsaExt.exceptionTarget f base new = none →
      program.lowerInstr (.ofProgram core) f base entry (.Prim dsts op argsV (some new))
        (CoreToFullSsa.programLink core link) = some rowBody →
      rowBody = .reference (.prim ⟨sop, argsV.val.map (CoreToFullSsa.operand entry),
        dsts.val.map (CoreToFullSsa.slot entry), some (CoreToFullSsa.blockPc f base new.val)⟩))

/-- The `(.BsGet .Integer unit flags)` row lowers to its reference primitive, on every kind of edge. -/
theorem rows_get_integer {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Option CoreToFullSsa.FunIndexTable} {unit flags : U32} :
    RowsTo program core f base entry link (.BsGet .Integer unit flags)
      (.bsGetInteger unit.val (CoreToFullSsa.flagEndian flags) (flags.val.testBit 2)) := by
  intro argsV dsts
  refine ⟨fun fail rowBody lowered => ?_, fun new row rowBody found empty plain lowered => ?_⟩
  · cases program with
    | reference old =>
      exfalso
      cases fail <;> simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
    | extended tables code =>
      simp only [LiftSsaExt.Program.lowerInstr] at lowered
      refine ⟨fun hf => ?_, fun edge handler hf caught => ?_⟩
      · subst hf
        simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, LiftSsaExt.prim,
          getInteger, CoreToFullSsa.Internal.continuation, primitiveBlock, LiftSsaExt.rawFailure] at lowered
        subst lowered
        exact .reference _ _ _ _
      · subst hf
        cases hc : CoreToFullSsa.Internal.continuation f base (some edge) with
        | none =>
          simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, LiftSsaExt.prim,
            getInteger, hc] at lowered
        | some a =>
          simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, LiftSsaExt.prim,
            getInteger, hc, LiftSsaExt.rawFailure] at lowered
          subst lowered
          simp [primitiveBlock, caught]
  · have next := LiftSsaExt.continuation_some (base := base) found empty
    cases program with
    | reference old =>
      simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
    | extended tables code =>
      simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, CoreToFullSsa.instr, CoreToFullSsa.prim,
        LiftSsaExt.prim, getInteger, primitiveBlock, LiftSsaExt.rawFailure, LiftSsaExt.callEdge, next, plain] at lowered
      exact lowered.symm

/-- The `(.BsGet .Binary unit flags)` row lowers to its reference primitive, on every kind of edge. -/
theorem rows_get_binary {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Option CoreToFullSsa.FunIndexTable} {unit flags : U32} :
    RowsTo program core f base entry link (.BsGet .Binary unit flags) (.bsGetBinary unit.val) := by
  intro argsV dsts
  refine ⟨fun fail rowBody lowered => ?_, fun new row rowBody found empty plain lowered => ?_⟩
  · cases program with
    | reference old =>
      exfalso
      cases fail <;> simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
    | extended tables code =>
      simp only [LiftSsaExt.Program.lowerInstr] at lowered
      refine ⟨fun hf => ?_, fun edge handler hf caught => ?_⟩
      · subst hf
        simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, LiftSsaExt.prim,
          CoreToFullSsa.Internal.continuation, primitiveBlock, LiftSsaExt.rawFailure] at lowered
        subst lowered
        exact .reference _ _ _ _
      · subst hf
        cases hc : CoreToFullSsa.Internal.continuation f base (some edge) with
        | none =>
          simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, LiftSsaExt.prim,
            hc] at lowered
        | some a =>
          simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, LiftSsaExt.prim,
            hc, LiftSsaExt.rawFailure] at lowered
          subst lowered
          simp [primitiveBlock, caught]
  · have next := LiftSsaExt.continuation_some (base := base) found empty
    cases program with
    | reference old =>
      simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
    | extended tables code =>
      simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, CoreToFullSsa.instr, CoreToFullSsa.prim,
        LiftSsaExt.prim, primitiveBlock, LiftSsaExt.rawFailure, LiftSsaExt.callEdge, next, plain] at lowered
      exact lowered.symm

/-- The `BsStartMatch` row lowers to the reference `bsStartMatch`, in both target programs. A caught row exists only
in the extended one (`noRef`). -/
theorem rows_start_match {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Option CoreToFullSsa.FunIndexTable}
    (noRef : ∀ old, program = .reference old → ∀ edge handler,
      LiftSsaExt.exceptionTarget f base edge = some handler → False) :
    RowsTo program core f base entry link .BsStartMatch .bsStartMatch := by
  intro argsV dsts
  refine ⟨fun fail rowBody lowered => ⟨fun hf => ?_, fun edge handler hf caught => ?_⟩,
    fun new row rowBody found empty plain lowered => ?_⟩
  · subst hf
    cases program with
    | reference old =>
      simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim,
        CoreToFullSsa.Internal.continuation] at lowered
      subst lowered
      exact .reference _ _ _ _
    | extended tables code =>
      simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr,
        CoreToFullSsa.prim, CoreToFullSsa.Internal.continuation, primitiveBlock, LiftSsaExt.rawFailure] at lowered
      subst lowered
      exact .reference _ _ _ _
  · subst hf
    cases program with
    | reference old => exact (noRef old rfl edge handler caught).elim
    | extended tables code =>
      cases hc : CoreToFullSsa.Internal.continuation f base (some edge) with
      | none =>
        simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr,
          CoreToFullSsa.prim, LiftSsaExt.prim, hc] at lowered
      | some a =>
        simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr,
          CoreToFullSsa.prim, hc, LiftSsaExt.rawFailure] at lowered
        subst lowered
        simp [primitiveBlock, caught]
  · have next := LiftSsaExt.continuation_some (base := base) found empty
    cases program with
    | reference old =>
      simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim, next] at lowered
      exact lowered.symm
    | extended tables code =>
      simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, CoreToFullSsa.instr, CoreToFullSsa.prim, primitiveBlock,
        LiftSsaExt.rawFailure, LiftSsaExt.callEdge, next, plain] at lowered
      exact lowered.symm

/-! ## The lifter's steps -/

/-- The parts of a read of a computed width: the context and size reads, then the failure edge and the primitive. -/
theorem fixed_parts {st after : FnLift} {input : LiftInput} {operands : Slice beam.BeamArg} {kind : ssa.BsKind}
    {sizeArg : beam.BeamArg} {index : Usize}
    (run : fixedBitBody st input operands kind true sizeArg index = ok (.Ok (), after)) :
    ∃ (container : beam.BeamArg) (v w : ssa.ValId) (mid ready : FnLift) (failure unitArg : beam.BeamArg)
      (unit : U64) (flagsArg : beam.BeamArg) (post : FnLift) (flags : U32),
      Slice.index_usize operands 1#usize = ok container ∧
      FnLift.read st input container index = ok (.Ok v, mid) ∧
      FnLift.read mid input sizeArg index = ok (.Ok w, ready) ∧
      Slice.index_usize operands 0#usize = ok failure ∧
      Slice.index_usize operands 4#usize = ok unitArg ∧
      BeamcCore.Lift.ssa.lift.uval unitArg = ok unit ∧
      Slice.index_usize operands 5#usize = ok flagsArg ∧
      FnLift.bs_flags post input flagsArg index = ok (.Ok flags) ∧
      LiftLiteral.continueLift (FnLift.fail_edge ready input failure index)
        (fun edge ready' => LiftLiteral.primitiveWrite ready' input operands 6#usize
          (.BsGet kind (UScalar.cast .U32 unit) flags) (twoValues v w) edge index) = ok (.Ok (), after) := by
  unfold fixedBitBody at run
  simp only [ite_true] at run
  obtain ⟨sizeFlag, st1, flagRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold LiftLiteral.checkedStep at flagRun
  obtain ⟨status, flagRead, flagRun⟩ := (bind_eq_ok _ _ _).mp flagRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective flagRun)
  obtain rfl := size_flag_none flagRead
  obtain ⟨v, mid, readRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold readBitOperand at readRun
  obtain ⟨container, cAt, readRun⟩ := (bind_eq_ok _ _ _).mp readRun
  obtain ⟨w, ready, sizeRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold bitFieldEnd at run
  obtain ⟨failure, failAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨edge, post, failRun, run⟩ := LiftLiteral.lift_continue_success run
  dsimp only at run
  obtain ⟨unitCast, unitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨unitArg, uAt, unitRun⟩ := (bind_eq_ok _ _ _).mp unitRun
  obtain ⟨unit, unitVal, unitRun⟩ := (bind_eq_ok _ _ _).mp unitRun
  obtain rfl := Result.ok_injective unitRun
  obtain ⟨flagsArg, flagsAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨flags, post', flagsRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold LiftLiteral.checkedStep at flagsRun
  obtain ⟨status', flagsRead, flagsRun⟩ := (bind_eq_ok _ _ _).mp flagsRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective flagsRun)
  have noFlag : flags ||| 0#u32 = flags := UScalar.eq_of_val_eq (by simp)
  refine ⟨container, v, w, mid, ready, failure, unitArg, unit, flagsArg, _, flags, cAt, readRun, sizeRun, failAt,
    uAt, unitVal, flagsAt, flagsRead, continue_intro failRun ?_⟩
  simpa [emitBitPrimitive, noFlag] using run

/-- The parts of `bs_start_match3`: the subject read, then the failure edge and the primitive. -/
theorem start_parts {st after : FnLift} {input : LiftInput} {operands : Slice beam.BeamArg} {index : Usize}
    {label : U32} (failAt : Slice.index_usize operands 0#usize = ok (.Label label))
    (run : bitstringBody (.start false) st input operands index = ok (.Ok (), after)) :
    ∃ (source : beam.BeamArg) (v : ssa.ValId) (ready : FnLift),
      Slice.index_usize operands 1#usize = ok source ∧
      FnLift.read st input source index = ok (.Ok v, ready) ∧
      LiftLiteral.continueLift (FnLift.fail_edge ready input (.Label label) index)
        (fun edge ready' => LiftLiteral.primitiveWrite ready' input operands 3#usize .BsStartMatch (oneValue v) edge
          index) = ok (.Ok (), after) := by
  simp only [bitstringBody] at run
  unfold startBitMatch startBitOperands at run
  simp only [failAt, bind_ok, Bool.false_eq_true, ite_false, Std.bind_assoc] at run
  obtain ⟨source, sAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨dest, dAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v, ready, readRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold startWithValue at run
  dsimp only at run
  obtain ⟨edge, post, failRun, run⟩ := LiftLiteral.lift_continue_success run
  refine ⟨source, v, ready, sAt, readRun, continue_intro failRun ?_⟩
  simpa only [LiftLiteral.primitiveWrite, LiftLiteral.writeResult, dAt, bind_ok] using run

/-- The `effect_of` of `bs_get_integer2` and `bs_get_binary2` lists its failure label. -/
theorem fixed_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (opcode : ins.opcode = 117#u16 ∨ ins.opcode = 119#u16)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of s input j = ok (.Ok e0))
    {label : U32} (failArg : ins.args.val[0]? = some (.Label label)) (nonzero : label ≠ 0#u32) :
    label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases opcode with opcode | opcode <;> rw [opcode] at run <;>
  ( reduce_at run
    obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e1, failed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e2, used, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e3, usedSize, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e4, defined, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    have same : a0 = .Label label := by
      obtain ⟨inside, a0Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a0At
      have hh : ins.args.val[(0#usize).val]? = some a0 := by rw [List.getElem?_eq_getElem inside, a0Val]
      change ins.args.val[0]? = some a0 at hh
      rw [hh] at failArg
      exact Option.some.inj failArg
    subst same
    rw [LiftB0MapSite.def_arg_edges defined, LiftB0MapSite.use_arg_edges usedSize, LiftB0MapSite.use_arg_edges used]
    exact LiftB0BifTrampoline.fail_arg_label nonzero failed )

/-- The `effect_of` of `bs_start_match3` and `bs_start_match4` lists its failure label. -/
theorem start_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (opcode : ins.opcode = 166#u16 ∨ ins.opcode = 170#u16)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of s input j = ok (.Ok e0))
    {label : U32} (failArg : ins.args.val[0]? = some (.Label label)) (nonzero : label ≠ 0#u32) :
    label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases opcode with opcode | opcode <;> rw [opcode] at run <;>
  ( reduce_at run
    obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e1, failed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e2, used, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e3, defined, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    have same : a0 = .Label label := by
      obtain ⟨inside, a0Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a0At
      have hh : ins.args.val[(0#usize).val]? = some a0 := by rw [List.getElem?_eq_getElem inside, a0Val]
      change ins.args.val[0]? = some a0 at hh
      rw [hh] at failArg
      exact Option.some.inj failArg
    subst same
    rw [LiftB0MapSite.def_arg_edges defined, LiftB0MapSite.use_arg_edges used]
    exact LiftB0BifTrampoline.fail_arg_label nonzero failed )

/-- The bytes of the literal `all`. -/
theorem all_bytes : beamc_core.utf8Bytes "all" = (toStr "all").val := by
  first | rfl | decide +kernel

theorem empty_not_all : (toStr "").val ≠ (toStr "all").val := by
  decide +kernel

/-- **The lifter takes the literal size `all` only where the source decodes it.** -/
theorem atom_name_all {ctx : Frontend.Context} {input : LiftInput} (sameModule : ctx.module = input.m)
    {st : FnLift} {arg : beam.BeamArg} {nm : Str}
    (named : FnLift.atom_name st input arg = ok nm)
    (compared : Str.Insts.CoreCmpPartialEqStr.eq nm (toStr "all") = ok true) :
    atomName ctx.module arg = some "all" := by
  unfold Str.Insts.CoreCmpPartialEqStr.eq at compared
  have bytes : nm.val = (toStr "all").val := by simpa using Result.ok_injective compared
  cases arg
  case Atom i =>
    simp only [FnLift.atom_name, lift, bind_ok] at named
    obtain ⟨str, sAt, named⟩ := (bind_eq_ok _ _ _).mp named
    obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ sAt
    have at' : ctx.module.atoms.val[i.val]? = some input.m.atoms.val[(UScalar.cast .Usize i).val] := by
      rw [sameModule, ← BeamcProofs.Lift.AtomTable.cast_u32_usize i]; exact List.getElem?_eq_getElem inside
    unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref at named
    split at named
    · obtain rfl := (Result.ok_injective named).symm
      rw [Slice.from_val, ← all_bytes] at bytes
      simp only [atomName, at', BeamcProofs.Lift.AtomTable.utf8Bytes_inj bytes]
    · simp at named
  all_goals
    exfalso
    simp only [FnLift.atom_name] at named
    obtain rfl := (Result.ok_injective named).symm
    exact absurd bytes empty_not_all

/-! ## The sites -/

/-- **The lifter's flag word has the source's signedness**, for every flags operand the source decodes. -/
theorem flags_signed {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {program : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real program folded)
    {s t : Frame} (site : FramePlacement core s t)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {st : FnLift} {index : Usize} {flagsArg : beam.BeamArg} {endian : Endian} {signed : Bool} {flags : U32}
    (decoded : bitsFlags site.context flagsArg = some (endian, signed))
    (flagsRun : FnLift.bs_flags st site.lifted.input flagsArg index = ok (.Ok flags)) :
    flags.val.testBit 2 = signed := by
  cases flagsArg with
  | Unsigned v =>
    obtain ⟨w, run, _, signedW⟩ := LiftBinaryFlags.bs_flags_unsigned st site.lifted.input site.context index decoded
    cases Result.ok_injective (run.symm.trans flagsRun)
    exact signedW
  | Nil =>
    obtain ⟨w, run, _, signedW⟩ := LiftBinaryFlags.bs_flags_nil st site.lifted.input site.context index decoded
    cases Result.ok_injective (run.symm.trans flagsRun)
    exact signedW
  | LiteralRef i => exact (site.literal_flag_word setting linked.literals decoded flagsRun).2
  | _ => simp [bitsFlags] at decoded

/-- The unit of a decoded `bs_get_integer2` or `bs_get_binary2` fits in 32 bits. -/
theorem decoded_unit {core : ssa.SsaProgram} (real : RealLift core) {m : beam.BeamModule}
    (member : m ∈ real.beam.modules.val) {ins : beam.BeamInstr} (inCode : ins ∈ m.code.val)
    (opcode : ins.opcode = 117#u16 ∨ ins.opcode = 119#u16) (unit : U64)
    (found : ins.args.val[4]? = some (.Unsigned unit)) : unit.val ≤ U32.max := by
  obtain ⟨decoded, dv, checked⟩ := DecoderFacts.decoded_checked real member inCode
  exact DecoderFacts.checked_fits (p := 4#usize) (q := 5#usize) (DecoderFacts.checked_narrowed checked)
    (by rcases opcode with h | h <;> rw [h] <;> with_unfolding_all rfl) found

variable {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World} {op : Nat}
  {instruction : LiftGuard.SourceInstruction}

/-- **A read of a computed width at a placement** (117, and 119 with a size operand), over its reference
primitive `sop`. -/
theorem fixed_get_site (p : PlacedAt runtime core real lifted folded entry s t op instruction)
    (opcode : p.ins.opcode = 117#u16 ∨ p.ins.opcode = 119#u16) {kind : ssa.BsKind}
    {fail ms sizeArg flagsArg dstArg : beam.BeamArg} {live unit : U64}
    (args : p.ins.args.val = [fail, ms, .Unsigned live, sizeArg, .Unsigned unit, flagsArg, dstArg])
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr p.site.state p.site.lifted.input p.site.bytecode p.site.block =
      ok (.Ok skip, after)) (skipZero : skip = 0#usize)
    (run : fixedBitBody p.site.state p.site.lifted.input p.ins.args.deref kind true sizeArg p.site.bytecode =
      ok (.Ok (), after))
    {sv sizeSrc : FullBeam.Src} {d : Nat} {fl : Option Nat} {sop : Prim}
    (msDec : p.site.context.src ms = some sv) (sizeDec : p.site.context.src sizeArg = some sizeSrc)
    (dDec : Frontend.register dstArg = some d) (target : p.site.context.failTarget fail = some fl)
    (fetched : folded.fetch s.frame.point = some (.reference (.exec sop [sv, sizeSrc] [d] fl)))
    (single : p.rest = [])
    (rows : ∀ (word flags : U32) (st : FnLift), word.val = unit.val →
      FnLift.bs_flags st p.site.lifted.input flagsArg p.site.bytecode = ok (.Ok flags) →
      RowsTo lifted core p.site.fn p.site.base p.site.entry.params.val real.funTable (.BsGet kind word flags) sop)
    (agrees : ∀ (x y : FullVal) (q : Process World), { s.process with reds := 0 } = { q with reds := 0 } →
      OutcomeAgree 1 (sop.eval runtime s.currentModule s.process [x, y]) (sop.eval runtime s.currentModule q [x, y]))
    (failKeeps : ∀ (x y : FullVal) (q : Process World) exc proc trace,
      sop.eval runtime s.currentModule q [x, y] = .failed exc proc trace → proc = q)
    (moves : LiftGuard.sourceStep runtime folded s ≠ .stuck) :
    ExecOutcome runtime folded lifted core s t := by
  obtain ⟨label, rfl, failCase⟩ := failTarget_cases target
  obtain ⟨inModule, xNarrow, -⟩ := LiftCleanEntry.placed_layout p.setting p.shape.toPlainBytecode p.site
  obtain ⟨dst, names, rfl, dstRange, aliasFree⟩ :=
    dst_of_register dDec xNarrow (p.below dstArg (by simp [args]))
  obtain ⟨x, y, value, sizeValue, srcsRead⟩ := LiftTestOpcodes.two_run fetched moves
  have inRange := p.inRange (arg := ms) (by simp [args])
  have sizeRange := p.inRange (arg := sizeArg) (by simp [args])
  obtain ⟨container, v, w, mid, readState, failure, unitArg, unitWord, flagsArg', post, flags, cAt, readRun, sizeRun,
    failAt, uAt, unitRun, flagsAt, flagsRun, body⟩ := fixed_parts run
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 1#usize) (x := ms) (by simp [args])).symm.trans cAt)
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 0#usize) (x := .Label label) (by simp [args])).symm.trans failAt)
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 4#usize) (x := .Unsigned unit) (by simp [args])).symm.trans uAt)
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 5#usize) (x := flagsArg) (by simp [args])).symm.trans flagsAt)
  have sameUnit : (UScalar.cast .U32 unitWord : U32).val = unit.val := by
    have word : unit = unitWord := by
      simp only [BeamcCore.Lift.ssa.lift.uval] at unitRun
      exact Result.ok_injective unitRun
    subst word
    have fits := decoded_unit real p.inModule p.inCode opcode unit (by simp [args])
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
  have row := rows _ flags post sameUnit flagsRun
  have firstMono := read_mono readRun p.site.active
  have midActive : mid.cur = some p.site.current := firstMono.fields.2.2.1.trans p.site.active
  have sizeMono := read_mono sizeRun midActive
  have sizeRangeMid : ArgInRange mid sizeArg := argInRange_of_lay firstMono.fields.2.1 sizeRange
  have others : p.ins.opcode.val ≠ 104 ∧ p.ins.opcode.val ≠ 61 := by
    rcases opcode with h | h <;> rw [h] <;> decide
  exact LiftRecordFamily.fail_prim_site_process edgeArgsRead p.setting p.shape.codeFits p.site p.uncaught p.stopAt
    p.within p.found (by rcases opcode with h | h <;> rw [h] <;> decide)
    (by rcases opcode with h | h <;> rw [h] <;> decide) dispatch skipZero
    (fun nonzero st e0 ran => fixed_edges p.found opcode ran (by simp [args]) nonzero)
    (fun _ => LabelNotTryBlock.site_label_not_try p.setting p.shape.codeFits p.shape.tries p.site p.found others.1
      others.2 (by simp [args]))
    (firstMono.trans sizeMono)
    (LiftEmissionGrowth.grows_of_keeps fun _ held => (LiftEmissionGrowth.Worker.read _ _ _ _
      (LiftEmissionGrowth.Worker.read _ _ _ _ held _ readRun).2.1 _ sizeRun).2.1)
    ((congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read _ _ _ _ _ sizeRun)).trans
      (congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read _ _ _ _ _ readRun)))
    ((LiftEmissionEffects.Worker.read _ _ _ _ _ sizeRun).trans (LiftEmissionEffects.Worker.read _ _ _ _ _ readRun))
    (arg_at (ins := p.ins) (k := 6#usize) (x := dstArg) (by simp [args])) names body dstRange aliasFree
    (fun dsts => (row _ dsts).1) (fun dsts => (row _ dsts).2) failCase fetched srcsRead (agrees x y) (failKeeps x y)
    (two_reads p.setting p.site p.linked readRun sizeRun inRange sizeRangeMid msDec value sizeDec sizeValue)
    (p.next single) p.agree.process moves

/-- **`bs_get_integer2`** (117). -/
theorem get_integer_opcode : OpcodeSites .binary 117 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨f, l, rfl, low, restEq, _⟩ := binary_lowered p.lowered family
  obtain ⟨fail, ms, live, sizeArg, unit, flagsArg, dstArg, sv, sizeSrc, d, fl, endian, signed, args, msDec, sizeDec,
    dDec, target, flagsDec, single⟩ := lower_get_integer p.opcode low
  obtain ⟨rfl, rfl⟩ := List.cons.inj single
  have opcode : p.ins.opcode = 117#u16 := UScalar.eq_of_val_eq (by rw [p.opcode]; rfl)
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  obtain ⟨run, skipZero⟩ := bitstring_dispatch_parts (kind := .getFixed .integer) p.found opcode dispatch
  simp only [bitstringBody, fixedBsKind] at run
  unfold fixedBitField at run
  simp only [ite_true] at run
  obtain ⟨sizeArg', sAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 3#usize) (x := sizeArg) (by simp [args])).symm.trans sAt)
  exact (fixed_get_site p (.inl opcode) args dispatch skipZero run msDec sizeDec dDec target p.fetched restEq
    (fun word flags st same flagsRun => by
      have row := rows_get_integer (program := lifted) (core := core) (f := p.site.fn) (base := p.site.base)
        (entry := p.site.entry.params.val) (link := real.funTable) (unit := word) (flags := flags)
      rw [flags_decoded p.setting p.site p.linked flagsDec flagsRun,
        flags_signed p.setting p.site p.linked flagsDec flagsRun, same] at row
      exact row)
    (fun x y q same => get_integer_agree runtime _ _ _ _ x y same)
    (fun x y q exc proc trace ran => get_integer_keeps q exc proc trace ran) (ne_stuck_of_next moves)).continuing

/-- **`bs_get_binary2` with a size operand** (119). The literal size `all` is
`LiftBitAllSite.get_binary_all`. -/
theorem get_binary_sized (p : PlacedAt runtime core real lifted folded entry s t 119 instruction)
    (family : instrFamily instruction = .binary)
    (sized : ∀ sizeArg, p.ins.args.val[3]? = some sizeArg → atomName p.site.context.module sizeArg ≠ some "all")
    {events : Trace} {s' : State World} (moves : LiftGuard.sourceStep runtime folded s = .next events s') :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  obtain ⟨f, l, rfl, low, restEq, _⟩ := binary_lowered p.lowered family
  obtain ⟨fail, ms, live, sizeArg, unit, flagsArg, dstArg, sv, d, fl, args, msDec, dDec, target, flagsDec,
    ⟨all, _⟩ | ⟨notAll, sizeSrc, sizeDec, single⟩⟩ := lower_get_binary p.opcode low
  · exact absurd all (sized sizeArg (by simp [args]))
  obtain ⟨rfl, rfl⟩ := List.cons.inj single
  have opcode : p.ins.opcode = 119#u16 := UScalar.eq_of_val_eq (by rw [p.opcode]; rfl)
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  obtain ⟨run, skipZero⟩ := bitstring_dispatch_parts (kind := .getFixed .binary) p.found opcode dispatch
  simp only [bitstringBody] at run
  unfold binaryBitField at run
  obtain ⟨sizeArg', sAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 3#usize) (x := sizeArg) (by simp [args])).symm.trans sAt)
  obtain ⟨sizeName, named, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨isAll, compared, run⟩ := (bind_eq_ok _ _ _).mp run
  have fixed : isAll = false := by
    cases isAll with
    | false => rfl
    | true => exact absurd (atom_name_all p.site.sameModule named compared) notAll
  subst fixed
  simp only [Bool.false_eq_true, ite_false] at run
  exact (fixed_get_site p (.inr opcode) args dispatch skipZero run msDec sizeDec dDec target p.fetched restEq
    (fun word flags st same flagsRun => by
      have row := rows_get_binary (program := lifted) (core := core) (f := p.site.fn) (base := p.site.base)
        (entry := p.site.entry.params.val) (link := real.funTable) (unit := word) (flags := flags)
      rw [same] at row
      exact row)
    (fun x y q same => get_binary_agree runtime _ _ x y same)
    (fun x y q exc proc trace ran => get_binary_keeps q exc proc trace ran) (ne_stuck_of_next moves)).continuing

/-- **`bs_start_match3`** (166). -/
theorem start_match_opcode : OpcodeSites .binary 166 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨f, l, rfl, low, restEq, _⟩ := binary_lowered p.lowered family
  obtain ⟨fail, src, live, dstArg, sv, d, fl, args, srcDec, dDec, target, single⟩ := lower_start_match p.opcode low
  obtain ⟨rfl, rfl⟩ := List.cons.inj single
  have opcode : p.ins.opcode = 166#u16 := UScalar.eq_of_val_eq (by rw [p.opcode]; rfl)
  obtain ⟨label, rfl, failCase⟩ := failTarget_cases target
  obtain ⟨-, xNarrow, -⟩ := LiftCleanEntry.placed_layout p.setting p.shape.toPlainBytecode p.site
  obtain ⟨dst, names, rfl, dstRange, aliasFree⟩ :=
    dst_of_register dDec xNarrow (p.below dstArg (by simp [args]))
  obtain ⟨x, value⟩ := read_one p.fetched (ne_stuck_of_next moves)
  have srcsRead : [sv].mapM (FullBeam.Src.read s.frame.regs) = some [x] := by
    rw [List.mapM_cons, value]; rfl
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  obtain ⟨run, skipZero⟩ := bitstring_dispatch_parts (kind := .start false) p.found
    (opcode.trans (by simp [bitstringOpcode])) dispatch
  obtain ⟨source, v, readState, sAt, readRun, body⟩ := start_parts
    (arg_at (ins := p.ins) (k := 0#usize) (x := .Label label) (by simp [args])) run
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 1#usize) (x := src) (by simp [args])).symm.trans sAt)
  have located := LiftSsaExt.module_function_at_of_callee (uniqueIds core real) p.site.linked
  have row := rows_start_match (program := lifted) (core := core) (f := p.site.fn) (base := p.site.base)
    (entry := p.site.entry.params.val) (link := real.funTable)
    (fun old same _ _ caught => LiftSsaExt.reference_no_handler (same ▸ p.setting.links)
      p.site.lifted.installed located caught)
  exact (LiftRecordFamily.fail_prim_site_process edgeArgsRead p.setting p.shape.codeFits p.site p.uncaught p.stopAt
    p.within p.found (by rw [opcode]; decide) (by rw [opcode]; decide) dispatch skipZero
    (fun nonzero st e0 ran => start_edges p.found (.inl opcode) ran (by simp [args]) nonzero)
    (fun _ => LabelNotTryBlock.site_label_not_try p.setting p.shape.codeFits p.shape.tries p.site p.found
      (by rw [opcode]; decide) (by rw [opcode]; decide) (by simp [args]))
    (read_mono readRun p.site.active)
    (LiftEmissionGrowth.grows_of_keeps fun _ held => (LiftEmissionGrowth.Worker.read _ _ _ _ held _ readRun).2.1)
    (congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read _ _ _ _ _ readRun))
    (LiftEmissionEffects.Worker.read _ _ _ _ _ readRun)
    (arg_at (ins := p.ins) (k := 3#usize) (x := dstArg) (by simp [args])) names body dstRange aliasFree
    (fun dsts => (row _ dsts).1) (fun dsts => (row _ dsts).2) failCase p.fetched srcsRead
    (fun q same => start_match_agree runtime _ x same)
    (fun q exc proc trace ran => start_match_keeps q exc proc trace ran)
    (context_reads p.setting p.site p.linked readRun (p.inRange (by simp [args])) srcDec value)
    (p.next restEq) p.agree.process (ne_stuck_of_next moves)).continuing

end BeamcProofs.Top.LiftBitGetSites
