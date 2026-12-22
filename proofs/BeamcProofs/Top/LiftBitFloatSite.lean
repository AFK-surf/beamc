import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftBitReadSites

/-! # `bs_get_float2` at a frame placement (F5: 118)

`get_float_decoded`, as `LiftBitReadSites.get_utf_decoded` with a second operand, the size.
-/

namespace BeamcProofs.Top.LiftBitFloatSite

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftLiteral (bitstringOpcode twoValues)
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftReadPrefix
open BeamcProofs.Top.LiftBitReadDecode
open BeamcProofs.Top.LiftBitReadSites (continue_intro flags_decoded)
open BeamcProofs.Top.LiftRecordFamilySites (dst_of_register arg_at src_of_register)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa.LiftSelectEdges

open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open private fixedBsKind bitstringBody fixedBitField fixedBitBody readBitOperand bitFieldEnd
  emitBitPrimitive bitstring_dispatch_parts from BeamcProofs.Sim.BeamToSsa.LiftRelocBitstring

set_option maxHeartbeats 2000000

variable {World : Type} {funIndex : Option CoreToFullSsa.FunIndexTable}

/-- The float read row on a plain label edge lowers to its reference primitive with that failure block. A
row with the default-size mark has no lowering. -/
theorem lower_get_float_label {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {argsV : alloc.vec.Vec ssa.ValId} {unit flags : U32} :
    ∀ (dsts : alloc.vec.Vec ssa.ValId) (new : U32) (row : ssa.SsaBlock) (rowBody : LiftSsaExt.Block),
      f.blocks.val[new.val]? = some row → row.params.val = [] → LiftSsaExt.exceptionTarget f base new = none →
      program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.BsGet .Float unit flags) argsV (some new))
        (CoreToFullSsa.programLink core funIndex) = some rowBody →
      rowBody = .reference (.prim ⟨.bsGetFloat unit.val (CoreToFullSsa.flagEndian flags),
        argsV.val.map (CoreToFullSsa.operand entry), dsts.val.map (CoreToFullSsa.slot entry),
        some (CoreToFullSsa.blockPc f base new.val)⟩) := by
  intro dsts new row rowBody found empty plain lowered
  have next := LiftSsaExt.continuation_some (base := base) found empty
  cases program with
  | reference old =>
    simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  | extended tables code =>
    by_cases marked : flags.val.testBit 8 = true
    · simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, CoreToFullSsa.instr, CoreToFullSsa.prim,
        LiftSsaExt.prim, LiftSsaExt.primitiveWithOperands, LiftSsaExt.getFloat, marked, LiftSsaExt.callEdge] at lowered
    · simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, CoreToFullSsa.instr, CoreToFullSsa.prim,
        LiftSsaExt.prim, LiftSsaExt.getFloat, marked, primitiveBlock, LiftSsaExt.rawFailure, LiftSsaExt.callEdge,
        next, plain] at lowered
      exact lowered.symm

/-- The parts of a float read: the context and size reads, then the failure edge and the primitive. The
size flag is `0`: the lifter refuses a literal default size here. -/
theorem float_parts {st after : FnLift} {input : LiftInput} {operands : Slice beam.BeamArg}
    {index : Usize} (run : bitstringBody (.getFixed .float) st input operands index = ok (.Ok (), after)) :
    ∃ (container sizeArg : beam.BeamArg) (v w : ssa.ValId) (mid ready : FnLift) (failure unitArg : beam.BeamArg)
      (unit : U64) (flagsArg : beam.BeamArg) (post : FnLift) (flags : U32),
      Slice.index_usize operands 1#usize = ok container ∧
      Slice.index_usize operands 3#usize = ok sizeArg ∧
      FnLift.read st input container index = ok (.Ok v, mid) ∧
      FnLift.read mid input sizeArg index = ok (.Ok w, ready) ∧
      Slice.index_usize operands 0#usize = ok failure ∧
      Slice.index_usize operands 4#usize = ok unitArg ∧
      BeamcCore.Lift.ssa.lift.uval unitArg = ok unit ∧
      Slice.index_usize operands 5#usize = ok flagsArg ∧
      FnLift.bs_flags post input flagsArg index = ok (.Ok flags) ∧
      LiftLiteral.continueLift (FnLift.fail_edge ready input failure index)
        (fun edge ready' => LiftLiteral.primitiveWrite ready' input operands 6#usize
          (.BsGet .Float (UScalar.cast .U32 unit) flags) (twoValues v w) edge index) = ok (.Ok (), after) := by
  simp only [bitstringBody, fixedBsKind] at run
  unfold fixedBitField at run
  simp only [ite_true] at run
  obtain ⟨sizeArg, sAt, run⟩ := (bind_eq_ok _ _ _).mp run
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
  refine ⟨container, sizeArg, v, w, mid, ready, failure, unitArg, unit, flagsArg, _, flags, cAt, sAt, readRun,
    sizeRun, failAt, uAt, unitVal, flagsAt, flagsRead, continue_intro failRun ?_⟩
  simpa [emitBitPrimitive, noFlag] using run

/-- The `effect_of` of `bs_get_float2` lists its failure label. -/
theorem float_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (opcode : ins.opcode = 118#u16)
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
  exact LiftB0BifTrampoline.fail_arg_label nonzero failed

theorem argInRange_of_lay {a b : FnLift} (lay : b.lay = a.lay) {arg : beam.BeamArg}
    (range : ArgInRange a arg) : ArgInRange b arg := by
  cases arg <;> simpa only [ArgInRange, lay] using range

/-- Two operand reads in a row, as `reads` of `label_prim_site_process`. -/
theorem two_reads {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (site : FramePlacement core s.frame t.frame)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {arg arg' : beam.BeamArg} {v w : ssa.ValId} {mid readState : FnLift}
    (readRun : FnLift.read site.state site.lifted.input arg site.bytecode = ok (.Ok v, mid))
    (secondRun : FnLift.read mid site.lifted.input arg' site.bytecode = ok (.Ok w, readState))
    (inRange : ArgInRange site.state arg) (inRange' : ArgInRange mid arg')
    {src src' : FullBeam.Src} {x y : FullVal}
    (decoded : site.context.src arg = some src) (value : src.read s.frame.regs = some x)
    (decoded' : site.context.src arg' = some src') (value' : src'.read s.frame.regs = some y) :
    ∀ readRow, readState.blocks.val[site.current.val]? = some readRow →
      readRow.instrs.val <+: site.original.instrs.val →
      readState.val_types.val <+: site.fn.val_types.val →
      readState.new_lits.val <+: site.lifted.emitted.new_lits.val →
      ∃ ready events, LiftBranchTrace.Prefix runtime program t ready events ∧
        ReadDone site readState readRow ready ∧
        ((twoValues v w).val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
          (FullSsa.Operand.read ready.frame.regs) = some [x, y] ∧
        ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
          ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
            t.frame.regs (CoreToFullSsa.slot site.entry.params.val a) := by
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  have firstMono := read_mono readRun site.active
  have midActive : mid.cur = some site.current := firstMono.fields.2.2.1.trans site.active
  have secondMono := read_mono secondRun midActive
  intro readRow rowAt later typesP litsP
  have typesKept : ∀ st : FnLift, st.val_types.val <+: site.fn.val_types.val →
      ∀ (id : ssa.ValId) (ty : ssa.ValType), st.val_types.val[id.val]? = some ty →
        site.fn.val_types.val[id.val]? = some ty := by
    intro st kept id ty found
    obtain ⟨more, whole⟩ := kept
    rw [← whole, List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]; exact found
  have valuesFit := site.lifted.values_fit typesP
  obtain ⟨midRow, midAt, _⟩ := firstMono.row _ site.prefixAt
  obtain ⟨lastRow, lastAt, midGrows⟩ := secondMono.row _ midAt
  obtain rfl := Option.some.inj (lastAt.symm.trans rowAt)
  obtain ⟨u, firstPrefix, firstDone, firstRead, firstGrows⟩ := read_step (runtime := runtime) site
    setting.links unique site.lifted.rows (ReadDone.start site) readRun decoded value inRange linked
    (secondMono.lits.trans litsP) midAt (midGrows.trans later) (typesKept _ (secondMono.types.trans typesP))
    site.lifted.fits.2 (by have := firstMono.types.length_le; have := secondMono.types.length_le; omega)
  obtain ⟨ready, secondPrefix, done, secondRead, secondGrows⟩ := read_step (runtime := runtime) site
    setting.links unique site.lifted.rows firstDone secondRun decoded' value' inRange' linked litsP rowAt
    later (typesKept _ typesP) site.lifted.fits.2 (by have := secondMono.types.length_le; omega)
  refine ⟨ready, [], firstPrefix.append secondPrefix, done, ?_, fun a small => ?_⟩
  · rw [show (twoValues v w).val = [v, w] from rfl]
    have carried : (CoreToFullSsa.operand site.entry.params.val v).read ready.frame.regs = some x := by
      rw [← firstRead]
      simp only [CoreToFullSsa.operand, FullSsa.Operand.read]
      exact secondGrows.kept v firstGrows.named
    simp [carried, secondRead]
  · exact (secondGrows.kept a (lt_of_lt_of_le small firstMono.types.length_le)).trans (firstGrows.kept a small)

/-- **`bs_get_float2` (118) at a frame placement.** `unitFits`: the lifter keeps the unit's low 32 bits; the
decoder refuses a wider one (`beam/validate.rs` `narrowed_positions`, position 4). -/
theorem get_float_decoded
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (op : ins.opcode.val = 118)
    (below : ∀ arg ∈ ins.args.val, RegisterBelow site.state.lay arg)
    (xNarrow : site.state.lay.nx.val ≤ 1024)
    (plain : ∀ dst, ins.args.val[6]? = some dst → ∀ r isY ty, dst ≠ .TypedReg r isY ty)
    (unitFits : ∀ unit : U64, ins.args.val[4]? = some (.Unsigned unit) → unit.val ≤ U32.max)
    (notTry : ∀ label : U32, ins.args.val[0]? = some (.Label label) → label ≠ 0#u32 → LabelNotTry site label)
    {f : FullBeam.Instr} {l : List FullBeam.Instr}
    (low : Frontend.lowerInstruction site.context s.frame.point.pc ins = some (f :: l))
    (fetched : source.fetch s.frame.point = some (.reference f))
    (nextOf : l = [] → site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    {s' : State World} {events : Trace} (moves : LiftGuard.sourceStep runtime source s = .next events s') :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨label, ms, live, sizeArg, unit, flagsArg, dstArg, n, d, pc, sizeSrc, endian, signed, args, nonzero,
    failPc, msDec, sizeDec, dDec, flagsDec, e⟩ := lower_get_float op low
  obtain ⟨rfl, rfl⟩ := List.cons.inj e
  have opcode : ins.opcode = bitstringOpcode (.getFixed .float) := UScalar.eq_of_val_eq (by rw [op]; rfl)
  obtain ⟨dst, rfl, rfl, dstRange, aliasFree⟩ :=
    dst_of_register dDec (plain dstArg (by simp [args])) xNarrow (below dstArg (by simp [args]))
  obtain ⟨xs, srcsRead⟩ := LiftB0Tuple.exec_reads fetched moves
  obtain ⟨x, y, value, sizeValue, rfl⟩ : ∃ x y, (FullBeam.Src.reg n).read s.frame.regs = some x ∧
      sizeSrc.read s.frame.regs = some y ∧ xs = [x, y] := by
    cases hx : (FullBeam.Src.reg n).read s.frame.regs with
    | none => simp [hx] at srcsRead
    | some x =>
      cases hy : sizeSrc.read s.frame.regs with
      | none => simp [hx, hy] at srcsRead
      | some y => exact ⟨x, y, rfl, rfl, by simpa [hx, hy, eq_comm] using srcsRead⟩
  have inRange := argInRange_of_registerBelow (below ms (by simp [args]))
  have sizeRange := argInRange_of_registerBelow (below sizeArg (by simp [args]))
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨run, skipZero⟩ := bitstring_dispatch_parts found opcode dispatch
  obtain ⟨container, sizeOperand, v, w, mid, readState, failure, unitArg, unitWord, flagsArg', post, flags, cAt,
    sAt, readRun, sizeRun, failAt, uAt, unitRun, flagsAt, flagsRun, body⟩ := float_parts run
  obtain rfl := Result.ok_injective ((arg_at (ins := ins) (k := 1#usize) (x := ms) (by simp [args])).symm.trans cAt)
  obtain rfl := Result.ok_injective ((arg_at (ins := ins) (k := 3#usize) (x := sizeArg) (by simp [args])).symm.trans sAt)
  obtain rfl := Result.ok_injective ((arg_at (ins := ins) (k := 0#usize) (x := .Label label) (by simp [args])).symm.trans failAt)
  obtain rfl := Result.ok_injective ((arg_at (ins := ins) (k := 4#usize) (x := .Unsigned unit) (by simp [args])).symm.trans uAt)
  obtain rfl := Result.ok_injective ((arg_at (ins := ins) (k := 5#usize) (x := flagsArg) (by simp [args])).symm.trans flagsAt)
  have sameUnit : (UScalar.cast .U32 unitWord : U32).val = unit.val := by
    have word : unit = unitWord := by
      simp only [BeamcCore.Lift.ssa.lift.uval] at unitRun
      exact Result.ok_injective unitRun
    subst word
    have fits := unitFits unit (by simp [args])
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
  have sameEndian := flags_decoded setting site linked flagsDec flagsRun
  subst sameEndian
  rw [← sameUnit] at fetched
  have firstMono := read_mono readRun site.active
  have midActive : mid.cur = some site.current := firstMono.fields.2.2.1.trans site.active
  have sizeMono := read_mono sizeRun midActive
  have sizeRangeMid : ArgInRange mid sizeArg := argInRange_of_lay firstMono.fields.2.1 sizeRange
  exact LiftRecordFamily.label_prim_site_process edgeArgsRead setting codeFits site stopAt within found
    (by rw [opcode]; decide) (by rw [opcode]; decide) dispatch skipZero nonzero
    (fun st e0 ran => float_edges found opcode ran (by simp [args]) nonzero)
    (notTry label (by simp [args]) nonzero)
    (firstMono.trans sizeMono)
    (LiftEmissionGrowth.grows_of_keeps fun _ held => (LiftEmissionGrowth.Worker.read _ _ _ _
      (LiftEmissionGrowth.Worker.read _ _ _ _ held _ readRun).2.1 _ sizeRun).2.1)
    ((congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read _ _ _ _ _ sizeRun)).trans
      (congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read _ _ _ _ _ readRun)))
    ((LiftEmissionEffects.Worker.read _ _ _ _ _ sizeRun).trans (LiftEmissionEffects.Worker.read _ _ _ _ _ readRun))
    (arg_at (ins := ins) (k := 6#usize) (x := dst.operand) (by simp [args])) body dstRange aliasFree
    lower_get_float_label failPc fetched srcsRead
    (fun q same => LiftBitReadPrims.get_float_agree runtime _ _ _ x y same)
    (two_reads setting site linked readRun sizeRun inRange sizeRangeMid (src_of_register msDec) value sizeDec sizeValue)
    (nextOf rfl) process (LiftRecordFamily.not_malformed_of_step_at fetched srcsRead moves)

end BeamcProofs.Top.LiftBitFloatSite
