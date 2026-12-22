import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftBitGetSites
import BeamcProofs.Top.LiftHop.BsMatchTry

/-! # `bs_skip_bits2` (G4 `binary`, 120)

The source runs `bsSkip`, the target the extended `bsSkipInteger`; the two evaluate alike
(`LiftBinaryEvalAgree.bsSkipInteger_eval`). The skip moves the cursor of the match context and writes no
register, so the sites are those of `LiftEffectSite`. The lifter's flag word is not read by the lowering.
-/

namespace BeamcProofs.Top.LiftBitSkipSite

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftLiteral (twoValues)
open BeamcProofs.Sim.BeamToSsa.LiftSelectEdges
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftExecOutcome
open BeamcProofs.Top.LiftReadPrefix
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftBitDecode
open BeamcProofs.Top.LiftRecordFamily (OutcomeAgree)
open BeamcProofs.Top.LiftBitReadSites (continue_intro)
open BeamcProofs.Top.LiftBitFloatSite (two_reads argInRange_of_lay)
open BeamcProofs.Top.LiftBitGetSites (consume_agree consume_keeps)
open BeamcProofs.Top.LiftRecordFamilySites (arg_at failTarget_cases)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open private evalIndependent from BeamcProofs.Spec.FullPrim
open private bitstringBody fixedBitField fixedBitBody readBitOperand bitFieldEnd emitBitPrimitive
  bitstring_dispatch_parts from BeamcProofs.Sim.BeamToSsa.LiftRelocBitstring

set_option maxHeartbeats 2000000

variable {World : Type}

theorem skip_agree (runtime : Runtime World) (caller unit : Nat) (ref size : FullVal) {p q : Process World}
    (same : { p with reds := 0 } = { q with reds := 0 }) :
    OutcomeAgree 0 ((Prim.bsSkip unit).eval runtime caller p [ref, size])
      ((Prim.bsSkip unit).eval runtime caller q [ref, size]) := by
  simp only [Prim.eval, evalIndependent]
  exact consume_agree same ref _ _ fun _ => rfl

theorem skip_keeps {runtime : Runtime World} {caller unit : Nat} {ref size : FullVal} (q : Process World)
    (exc : Exception) (proc : Process World) (trace : Trace)
    (run : (Prim.bsSkip unit).eval runtime caller q [ref, size] = .failed exc proc trace) : proc = q := by
  simp only [Prim.eval, evalIndependent] at run
  exact consume_keeps run

/-- The `BsSkip Integer` row without an edge, and on an edge to a handler landing. -/
theorem lower_skip_of {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Option CoreToFullSsa.FunIndexTable} {unit flags : U32}
    {argsV : alloc.vec.Vec ssa.ValId} :
    ∀ (dsts : alloc.vec.Vec ssa.ValId) (fail : Option ssa.BlockId) (rowBody : LiftSsaExt.Block),
      program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.BsSkip .Integer unit flags) argsV fail)
        (CoreToFullSsa.programLink core link) = some rowBody →
      (fail = none → LiftSsaExt.PrimitiveBlock (.bsSkipInteger unit.val) (argsV.val.map (CoreToFullSsa.operand entry))
        (dsts.val.map (CoreToFullSsa.slot entry)) none rowBody) ∧
      (∀ edge handler, fail = some edge → LiftSsaExt.exceptionTarget f base edge = some handler →
        rowBody = .caughtPrimitive (.bsSkipInteger unit.val) (argsV.val.map (CoreToFullSsa.operand entry))
          (dsts.val.map (CoreToFullSsa.slot entry)) handler) := by
  intro dsts fail rowBody lowered
  cases program with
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
      exact .extended _ _ _ _
    · subst hf
      exact LiftSsaExt.bs_skip_integer_caught (link := CoreToFullSsa.programLink core link) caught lowered

/-- The `BsSkip Integer` row on a plain label edge. -/
theorem lower_skip_label {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Option CoreToFullSsa.FunIndexTable} {unit flags : U32}
    {argsV : alloc.vec.Vec ssa.ValId} :
    ∀ (dsts : alloc.vec.Vec ssa.ValId) (new : U32) (row : ssa.SsaBlock) (rowBody : LiftSsaExt.Block),
      f.blocks.val[new.val]? = some row → row.params.val = [] → LiftSsaExt.exceptionTarget f base new = none →
      program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.BsSkip .Integer unit flags) argsV (some new))
        (CoreToFullSsa.programLink core link) = some rowBody →
      LiftSsaExt.PrimitiveBlock (.bsSkipInteger unit.val) (argsV.val.map (CoreToFullSsa.operand entry))
        (dsts.val.map (CoreToFullSsa.slot entry)) (some (CoreToFullSsa.blockPc f base new.val)) rowBody := by
  intro dsts new row rowBody found empty plain lowered
  have next := LiftSsaExt.continuation_some (base := base) found empty
  cases program with
  | reference old =>
    simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  | extended tables code =>
    simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, CoreToFullSsa.instr, CoreToFullSsa.prim,
      LiftSsaExt.prim, primitiveBlock, LiftSsaExt.rawFailure, LiftSsaExt.callEdge, next, plain] at lowered
    subst lowered
    exact .extended _ _ _ _

/-- The parts of `bs_skip_bits2`: the context and size reads, then the failure edge and the primitive. -/
theorem skip_parts {st after : FnLift} {input : LiftInput} {operands : Slice beam.BeamArg}
    {sizeArg : beam.BeamArg} {index : Usize}
    (run : fixedBitBody st input operands .Integer false sizeArg index = ok (.Ok (), after)) :
    ∃ (container : beam.BeamArg) (v w : ssa.ValId) (mid ready : FnLift) (failure unitArg : beam.BeamArg)
      (unit : U64) (word : U32),
      Slice.index_usize operands 1#usize = ok container ∧
      FnLift.read st input container index = ok (.Ok v, mid) ∧
      FnLift.read mid input sizeArg index = ok (.Ok w, ready) ∧
      Slice.index_usize operands 0#usize = ok failure ∧
      Slice.index_usize operands 3#usize = ok unitArg ∧
      BeamcCore.Lift.ssa.lift.uval unitArg = ok unit ∧
      LiftLiteral.continueLift (FnLift.fail_edge ready input failure index)
        (fun edge ready' => do
          let next ← FnLift.prim0 ready' (.BsSkip .Integer (UScalar.cast .U32 unit) word) (twoValues v w) edge
          ok (.Ok (), next)) = ok (.Ok (), after) := by
  unfold fixedBitBody at run
  simp only [Bool.false_eq_true, ite_false] at run
  obtain ⟨sizeFlag, st1, flagRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold LiftLiteral.checkedStep at flagRun
  obtain ⟨status, flagRead, flagRun⟩ := (bind_eq_ok _ _ _).mp flagRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective flagRun)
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
  refine ⟨container, v, w, mid, ready, failure, unitArg, unit, flags ||| sizeFlag, cAt, readRun, sizeRun, failAt,
    uAt, unitVal, continue_intro failRun ?_⟩
  simpa [emitBitPrimitive] using run

/-- The `effect_of` of `bs_skip_bits2` lists its failure label. -/
theorem skip_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (opcode : ins.opcode = 120#u16)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of s input j = ok (.Ok e0))
    {label : U32} (failArg : ins.args.val[0]? = some (.Label label)) (nonzero : label ≠ 0#u32) :
    label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [opcode] at run
  reduce_at run
  obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e1, failed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e2, used, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e3, usedSize, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
  have same : a0 = .Label label := by
    obtain ⟨inside, a0Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a0At
    have hh : ins.args.val[(0#usize).val]? = some a0 := by rw [List.getElem?_eq_getElem inside, a0Val]
    change ins.args.val[0]? = some a0 at hh
    rw [hh] at failArg
    exact Option.some.inj failArg
  subst same
  rw [LiftB0MapSite.use_arg_edges usedSize, LiftB0MapSite.use_arg_edges used]
  exact LiftB0BifTrampoline.fail_arg_label nonzero failed

/-- The unit of a decoded `bs_skip_bits2` fits in 32 bits. -/
theorem decoded_unit {core : ssa.SsaProgram} (real : RealLift core) {m : beam.BeamModule}
    (member : m ∈ real.beam.modules.val) {ins : beam.BeamInstr} (inCode : ins ∈ m.code.val)
    (opcode : ins.opcode = 120#u16) (unit : U64)
    (found : ins.args.val[3]? = some (.Unsigned unit)) : unit.val ≤ U32.max := by
  obtain ⟨decoded, dv, checked⟩ := DecoderFacts.decoded_checked real member inCode
  exact DecoderFacts.checked_fits (p := 3#usize) (q := 4#usize) (DecoderFacts.checked_narrowed checked)
    (by rw [opcode]; with_unfolding_all rfl) found

/-- **`bs_skip_bits2`** (120). -/
theorem skip_bits_opcode : OpcodeSites .binary 120 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨f, l, rfl, low, restEq, _⟩ := binary_lowered p.lowered family
  obtain ⟨fail, ms, sizeArg, unit, flagsArg, sv, sizeSrc, fl, args, msDec, sizeDec, target, single⟩ :=
    lower_skip_bits p.opcode low
  obtain ⟨rfl, rfl⟩ := List.cons.inj single
  have opcode : p.ins.opcode = 120#u16 := UScalar.eq_of_val_eq (by rw [p.opcode]; rfl)
  have runs := ne_stuck_of_next moves
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  obtain ⟨run, skipZero⟩ := bitstring_dispatch_parts (kind := .skipBits) p.found opcode dispatch
  simp only [bitstringBody] at run
  unfold fixedBitField at run
  simp only [Bool.false_eq_true, ite_false] at run
  obtain ⟨sizeArg', sAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 2#usize) (x := sizeArg) (by simp [args])).symm.trans sAt)
  obtain ⟨label, rfl, failCase⟩ := failTarget_cases target
  have fetched := p.fetched
  obtain ⟨x, y, value, sizeValue, srcsRead⟩ := LiftTestOpcodes.two_run fetched runs
  obtain ⟨container, v, w, mid, readState, failure, unitArg, unitWord, word, cAt, readRun, sizeRun, failAt, uAt,
    unitRun, body⟩ := skip_parts run
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 1#usize) (x := ms) (by simp [args])).symm.trans cAt)
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 0#usize) (x := .Label label) (by simp [args])).symm.trans failAt)
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 3#usize) (x := .Unsigned unit) (by simp [args])).symm.trans uAt)
  have sameUnit : (UScalar.cast .U32 unitWord : U32).val = unit.val := by
    have same : unit = unitWord := by
      simp only [BeamcCore.Lift.ssa.lift.uval] at unitRun
      exact Result.ok_injective unitRun
    subst same
    have fits := decoded_unit real p.inModule p.inCode opcode unit (by simp [args])
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
  have firstMono := read_mono readRun p.site.active
  have midActive : mid.cur = some p.site.current := firstMono.fields.2.2.1.trans p.site.active
  have mono := firstMono.trans (read_mono sizeRun midActive)
  have grows : LiftEmissionGrowth.Grows p.site.state readState :=
    LiftEmissionGrowth.grows_of_keeps fun _ held => (LiftEmissionGrowth.Worker.read _ _ _ _
      (LiftEmissionGrowth.Worker.read _ _ _ _ held _ readRun).2.1 _ sizeRun).2.1
  have labels : readState.label_block = p.site.state.label_block :=
    (congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read _ _ _ _ _ sizeRun)).trans
      (congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read _ _ _ _ _ readRun))
  have reads := two_reads (program := lifted) p.setting p.site p.linked readRun sizeRun
    (p.inRange (arg := ms) (by simp [args]))
    (argInRange_of_lay firstMono.fields.2.1 (p.inRange (arg := sizeArg) (by simp [args])))
    msDec value sizeDec sizeValue
  have evals : ∀ q : Process World,
      (LiftSsaExt.Primitive.bsSkipInteger (UScalar.cast .U32 unitWord : U32).val).eval runtime s.currentModule q
          [x, y] =
        (Prim.bsSkip unit.val).eval runtime s.currentModule q [x, y] := fun q => by
    rw [sameUnit]
    exact LiftBinaryEvalAgree.bsSkipInteger_eval runtime _ q unit.val x y
  have safe := LiftRecordFamily.not_malformed_of_step_at fetched srcsRead runs
  rcases failCase with ⟨rfl, rfl⟩ | ⟨nonzero, pc, rfl, failPc⟩
  · exact (LiftEffectSite.handler_effect_site p.setting p.shape.codeFits p.site p.uncaught p.stopAt p.within dispatch
      skipZero mono grows labels body lower_skip_of fetched srcsRead evals
      (fun q same => skip_agree runtime _ _ x y same) (fun q exc proc trace ran => skip_keeps q exc proc trace ran)
      (fun readRow h1 h2 h3 h4 => by
        obtain ⟨ready, events, a, b, c, _⟩ := reads readRow h1 h2 h3 h4
        exact ⟨ready, events, a, b, c⟩)
      (p.next restEq) p.agree.process safe).continuing
  · exact (LiftEffectSite.label_effect_site edgeArgsRead p.setting p.shape.codeFits p.site p.stopAt p.within p.found
      (by rw [opcode]; decide) (by rw [opcode]; decide) dispatch skipZero nonzero
      (fun st e0 ran => skip_edges p.found opcode ran (by simp [args]) nonzero)
      (LabelNotTryBlock.site_label_not_try p.setting p.shape.codeFits p.shape.tries p.site p.found
        (by rw [opcode]; decide) (by rw [opcode]; decide) (by simp [args]))
      mono grows labels
      ((LiftEmissionEffects.Worker.read _ _ _ _ _ sizeRun).trans (LiftEmissionEffects.Worker.read _ _ _ _ _ readRun))
      body lower_skip_label failPc fetched srcsRead evals
      (fun q same => skip_agree runtime _ _ x y same) reads (p.next restEq) p.agree.process safe).continuing

end BeamcProofs.Top.LiftBitSkipSite
