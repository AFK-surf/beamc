import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftBitReadDecode
import BeamcProofs.Top.LiftBitReadPrims
import BeamcProofs.Top.LiftEffectSite
import BeamcProofs.Top.LiftHop.BsMatchDispatch
import BeamcProofs.Top.LiftRecordFamilySites

/-! # UTF reads at a frame placement (F5: 138–143)

`get_utf_decoded` / `skip_utf_decoded`: a placed `bs_get_utf8/16/32` or `bs_skip_utf8/16/32` that takes a
continuing step is a continuing site. The operand shapes, the encoding and the failure label come from
the source decoding (`LiftBitReadDecode`); the lifter's flag word gives the same byte order
(`flags_decoded`). The read moves the match context on both sides (`LiftBitReadPrims.utf_agree`).
-/

namespace BeamcProofs.Top.LiftBitReadSites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftLiteral (UtfBitKind bitstringOpcode oneValue)
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftReadPrefix
open BeamcProofs.Top.LiftBitReadDecode
open BeamcProofs.Top.LiftRecordFamilySites (dst_of_register arg_at read_one src_of_register)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa.LiftSelectEdges

open private bitsFlags from BeamcProofs.Frontend.DecodeInstructions
open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open private utfBsKind bitstringBody utfBitField readBitOperand bitFieldEnd emitBitPrimitive
  bitstring_dispatch_parts from BeamcProofs.Sim.BeamToSsa.LiftRelocBitstring

set_option maxHeartbeats 2000000

variable {World : Type} {funIndex : Option CoreToFullSsa.FunIndexTable}

/-! ## The flag word -/

/-- **The lifter's flag word has the source's byte order**, for every flags operand the source decodes. -/
theorem flags_decoded {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {program : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real program folded)
    {s t : Frame} (site : FramePlacement core s t)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {st : FnLift} {index : Usize} {flagsArg : beam.BeamArg} {endian : Endian} {signed : Bool} {flags : U32}
    (decoded : bitsFlags site.context flagsArg = some (endian, signed))
    (flagsRun : FnLift.bs_flags st site.lifted.input flagsArg index = ok (.Ok flags)) :
    CoreToFullSsa.flagEndian flags = endian := by
  cases flagsArg with
  | Unsigned v =>
    obtain ⟨w, run, endianW, _⟩ := LiftBinaryFlags.bs_flags_unsigned st site.lifted.input site.context index decoded
    cases Result.ok_injective (run.symm.trans flagsRun)
    exact endianW
  | Nil =>
    obtain ⟨w, run, endianW, _⟩ := LiftBinaryFlags.bs_flags_nil st site.lifted.input site.context index decoded
    cases Result.ok_injective (run.symm.trans flagsRun)
    exact endianW
  | LiteralRef i => exact (site.literal_flag_word setting linked.literals decoded flagsRun).1
  | _ => simp [bitsFlags] at decoded

/-- The encoding of the lifted row is the decoded one. -/
theorem encoding_decoded {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {program : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real program folded)
    {s t : Frame} (site : FramePlacement core s t)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {st : FnLift} {index : Usize} {flagsArg : beam.BeamArg} {kind : UtfBitKind} {enc : UtfEncoding} {flags : U32}
    (encoding : EncodingOf site.context flagsArg kind enc)
    (flagsRun : FnLift.bs_flags st site.lifted.input flagsArg index = ok (.Ok flags)) :
    CoreToFullSsa.utfEncoding (utfBsKind kind) flags = enc := by
  cases kind with
  | utf8 => obtain ⟨rfl, _⟩ := encoding; rfl
  | utf16 =>
    obtain ⟨endian, signed, decoded, rfl⟩ := encoding
    simp only [utfBsKind, CoreToFullSsa.utfEncoding, flags_decoded setting site linked decoded flagsRun]
  | utf32 =>
    obtain ⟨endian, signed, decoded, rfl⟩ := encoding
    simp only [utfBsKind, CoreToFullSsa.utfEncoding, flags_decoded setting site linked decoded flagsRun]

/-! ## The linked rows -/

/-- The UTF read row on a plain label edge lowers to its reference primitive with that failure block. -/
theorem lower_get_utf_label {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {argsV : alloc.vec.Vec ssa.ValId} {kind : UtfBitKind} {flags : U32} :
    ∀ (dsts : alloc.vec.Vec ssa.ValId) (new : U32) (row : ssa.SsaBlock) (rowBody : LiftSsaExt.Block),
      f.blocks.val[new.val]? = some row → row.params.val = [] → LiftSsaExt.exceptionTarget f base new = none →
      program.lowerInstr (.ofProgram core) f base entry
        (.Prim dsts (.BsGet (utfBsKind kind) 0#u32 flags) argsV (some new))
        (CoreToFullSsa.programLink core funIndex) = some rowBody →
      rowBody = .reference (.prim ⟨.bsGetUtf (CoreToFullSsa.utfEncoding (utfBsKind kind) flags) false,
        argsV.val.map (CoreToFullSsa.operand entry), dsts.val.map (CoreToFullSsa.slot entry),
        some (CoreToFullSsa.blockPc f base new.val)⟩) := by
  intro dsts new row rowBody found empty plain lowered
  have next := LiftSsaExt.continuation_some (base := base) found empty
  cases kind <;> simp only [utfBsKind] at lowered ⊢
  all_goals
    cases program with
    | reference old =>
      simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
    | extended tables code =>
      simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, CoreToFullSsa.instr, CoreToFullSsa.prim,
        LiftSsaExt.prim, primitiveBlock, LiftSsaExt.rawFailure, LiftSsaExt.callEdge, next, plain] at lowered
      exact lowered.symm

/-- The UTF skip row on a plain label edge. -/
theorem lower_skip_utf_label {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {argsV : alloc.vec.Vec ssa.ValId} {kind : UtfBitKind} {flags : U32} :
    ∀ (dsts : alloc.vec.Vec ssa.ValId) (new : U32) (row : ssa.SsaBlock) (rowBody : LiftSsaExt.Block),
      f.blocks.val[new.val]? = some row → row.params.val = [] → LiftSsaExt.exceptionTarget f base new = none →
      program.lowerInstr (.ofProgram core) f base entry
        (.Prim dsts (.BsSkip (utfBsKind kind) 0#u32 flags) argsV (some new))
        (CoreToFullSsa.programLink core funIndex) = some rowBody →
      rowBody = .reference (.prim ⟨.bsGetUtf (CoreToFullSsa.utfEncoding (utfBsKind kind) flags) true,
        argsV.val.map (CoreToFullSsa.operand entry), dsts.val.map (CoreToFullSsa.slot entry),
        some (CoreToFullSsa.blockPc f base new.val)⟩) := by
  intro dsts new row rowBody found empty plain lowered
  have next := LiftSsaExt.continuation_some (base := base) found empty
  cases kind <;> simp only [utfBsKind] at lowered ⊢
  all_goals
    cases program with
    | reference old =>
      simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
    | extended tables code =>
      simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, CoreToFullSsa.instr, CoreToFullSsa.prim,
        LiftSsaExt.prim, primitiveBlock, LiftSsaExt.rawFailure, LiftSsaExt.callEdge, next, plain] at lowered
      exact lowered.symm

/-! ## The lifter's run -/

theorem continue_intro {α β : Type} {first : LiftLiteral.LiftResult α} {next : α → FnLift → LiftLiteral.LiftResult β}
    {value : α} {result : β} {st after : FnLift}
    (run : first = ok (.Ok value, st)) (rest : next value st = ok (.Ok result, after)) :
    LiftLiteral.continueLift first next = ok (.Ok result, after) := by
  unfold LiftLiteral.continueLift
  rw [run]
  simpa only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using rest

/-- The parts of a UTF read or skip: the context read, then the failure edge and the primitive. -/
theorem utf_parts {st after : FnLift} {input : LiftInput} {operands : Slice beam.BeamArg} {kind : UtfBitKind}
    {get : Bool} {index : Usize} (run : bitstringBody (.utf get kind) st input operands index = ok (.Ok (), after)) :
    ∃ (container : beam.BeamArg) (v : ssa.ValId) (ready : FnLift) (failure flagsArg : beam.BeamArg) (post : FnLift)
      (flags : U32),
      Slice.index_usize operands 1#usize = ok container ∧
      FnLift.read st input container index = ok (.Ok v, ready) ∧
      Slice.index_usize operands 0#usize = ok failure ∧
      Slice.index_usize operands 3#usize = ok flagsArg ∧
      FnLift.bs_flags post input flagsArg index = ok (.Ok flags) ∧
      LiftLiteral.continueLift (FnLift.fail_edge ready input failure index)
        (fun edge ready' => emitBitPrimitive ready' input operands (if get then some 4#usize else none)
          (if get then .BsGet (utfBsKind kind) 0#u32 flags else .BsSkip (utfBsKind kind) 0#u32 flags)
          (oneValue v) edge index) = ok (.Ok (), after) := by
  simp only [bitstringBody] at run
  unfold utfBitField at run
  obtain ⟨v, ready, readRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold readBitOperand at readRun
  obtain ⟨container, cAt, readRun⟩ := (bind_eq_ok _ _ _).mp readRun
  unfold bitFieldEnd at run
  obtain ⟨failure, failAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨edge, post, failRun, run⟩ := LiftLiteral.lift_continue_success run
  simp only [bind_ok] at run
  obtain ⟨flagsArg, flagsAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨flags, post', flagsRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold LiftLiteral.checkedStep at flagsRun
  obtain ⟨status, flagsRead, flagsRun⟩ := (bind_eq_ok _ _ _).mp flagsRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective flagsRun)
  refine ⟨container, v, ready, failure, flagsArg, _, flags, cAt, readRun, failAt, flagsAt, flagsRead,
    continue_intro failRun ?_⟩
  cases get <;> first | exact run | simpa using run

/-- The `effect_of` of a UTF read or skip lists its failure label. -/
theorem utf_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr} {get : Bool}
    {kind : UtfBitKind} (atIndex : input.m.code.val[j.val]? = some ins)
    (opcode : ins.opcode = bitstringOpcode (.utf get kind))
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of s input j = ok (.Ok e0))
    {label : U32} (failArg : ins.args.val[0]? = some (.Label label)) (nonzero : label ≠ 0#u32) :
    label ∈ e0.edges.val := by
  have first : ∀ a0, alloc.vec.Vec.index_usize ins.args 0#usize = ok a0 → a0 = .Label label := by
    intro a0 a0At
    obtain ⟨inside, a0Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a0At
    have hh : ins.args.val[(0#usize).val]? = some a0 := by rw [List.getElem?_eq_getElem inside, a0Val]
    change ins.args.val[0]? = some a0 at hh
    rw [hh] at failArg
    exact Option.some.inj failArg
  have literal : ins.opcode = 138#u16 ∨ ins.opcode = 139#u16 ∨ ins.opcode = 140#u16 ∨ ins.opcode = 141#u16 ∨
      ins.opcode = 142#u16 ∨ ins.opcode = 143#u16 := by
    cases get <;> cases kind
    · exact .inr (.inl opcode)
    · exact .inr (.inr (.inr (.inl opcode)))
    · exact .inr (.inr (.inr (.inr (.inr opcode))))
    · exact .inl opcode
    · exact .inr (.inr (.inl opcode))
    · exact .inr (.inr (.inr (.inr (.inl opcode))))
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases literal with h | h | h | h | h | h <;> rw [h] at run
  all_goals
    reduce_at run
    obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := first _ a0At
    obtain ⟨e1, failed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e2, used, run⟩ := (bind_eq_ok _ _ _).mp run
    first
      | (obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
         obtain ⟨e3, defined, run⟩ := (bind_eq_ok _ _ _).mp run
         obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
         rw [LiftB0MapSite.def_arg_edges defined, LiftB0MapSite.use_arg_edges used]
         exact LiftB0BifTrampoline.fail_arg_label nonzero failed)
      | (obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
         rw [LiftB0MapSite.use_arg_edges used]
         exact LiftB0BifTrampoline.fail_arg_label nonzero failed)

theorem utf_opcode_eq {ins : beam.BeamInstr} {get : Bool} {kind : UtfBitKind}
    (op : ins.opcode.val = utfOpcode get kind) : ins.opcode = bitstringOpcode (.utf get kind) :=
  UScalar.eq_of_val_eq (by rw [op]; cases get <;> cases kind <;> rfl)

/-! ## The sites -/

/-- The context operand's read, for either site (`reads` of `label_prim_site_process`). -/
theorem context_reads {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (site : FramePlacement core s.frame t.frame)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {arg : beam.BeamArg} {v : ssa.ValId} {readState : FnLift}
    (readRun : FnLift.read site.state site.lifted.input arg site.bytecode = ok (.Ok v, readState))
    (inRange : ArgInRange site.state arg) {src : FullBeam.Src} {x : FullVal}
    (decoded : site.context.src arg = some src) (value : src.read s.frame.regs = some x) :
    ∀ readRow, readState.blocks.val[site.current.val]? = some readRow →
      readRow.instrs.val <+: site.original.instrs.val →
      readState.val_types.val <+: site.fn.val_types.val →
      readState.new_lits.val <+: site.lifted.emitted.new_lits.val →
      ∃ ready events, LiftBranchTrace.Prefix runtime program t ready events ∧
        ReadDone site readState readRow ready ∧
        ((oneValue v).val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
          (FullSsa.Operand.read ready.frame.regs) = some [x] ∧
        ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
          ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
            t.frame.regs (CoreToFullSsa.slot site.entry.params.val a) := by
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  have readMono := read_mono readRun site.active
  intro readRow rowAt later typesP litsP
  have typesKept1 : ∀ (id : ssa.ValId) (ty : ssa.ValType), readState.val_types.val[id.val]? = some ty →
      site.fn.val_types.val[id.val]? = some ty := by
    intro id ty found'
    obtain ⟨more, whole⟩ := typesP
    rw [← whole, List.getElem?_append_left (List.getElem?_eq_some_iff.mp found').1]; exact found'
  let events : Trace := []
  obtain ⟨ready, run, done, operandRead, grows⟩ := read_step (runtime := runtime) site
    setting.links unique site.lifted.rows (ReadDone.start site) readRun decoded value inRange linked litsP rowAt
    later typesKept1 site.lifted.fits.2 (site.lifted.values_fit typesP |> fun h => by
      have := readMono.types.length_le; omega)
  refine ⟨ready, events, run, done, ?_, fun a small => grows.kept a small⟩
  rw [show (oneValue v).val = [v] from rfl]
  simp [operandRead]

/-- **`bs_get_utf8/16/32` (138, 140, 142) at a frame placement.** -/
theorem get_utf_decoded
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (kind : UtfBitKind) (op : ins.opcode.val = utfOpcode true kind)
    (below : ∀ arg ∈ ins.args.val, RegisterBelow site.state.lay arg)
    (xNarrow : site.state.lay.nx.val ≤ 1024)
    (plain : ∀ dst, ins.args.val[4]? = some dst → ∀ r isY ty, dst ≠ .TypedReg r isY ty)
    (notTry : ∀ label : U32, ins.args.val[0]? = some (.Label label) → label ≠ 0#u32 → LabelNotTry site label)
    {f : FullBeam.Instr} {l : List FullBeam.Instr}
    (low : Frontend.lowerInstruction site.context s.frame.point.pc ins = some (f :: l))
    (fetched : source.fetch s.frame.point = some (.reference f))
    (nextOf : l = [] → site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    {s' : State World} {events : Trace} (moves : LiftGuard.sourceStep runtime source s = .next events s') :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨label, ms, live, flagsArg, dstArg, n, d, pc, enc, args, nonzero, failPc, msDec, dDec, encoding, e⟩ :=
    lower_get_utf kind op low
  obtain ⟨rfl, rfl⟩ := List.cons.inj e
  have opcode := utf_opcode_eq op
  obtain ⟨dst, rfl, rfl, dstRange, aliasFree⟩ :=
    dst_of_register dDec (plain dstArg (by simp [args])) xNarrow (below dstArg (by simp [args]))
  obtain ⟨x, value⟩ := read_one fetched moves
  have inRange := argInRange_of_registerBelow (below ms (by simp [args]))
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨run, skipZero⟩ := bitstring_dispatch_parts found opcode dispatch
  obtain ⟨container, v, readState, failure, flagsArg', post, flags, cAt, readRun, failAt, flagsAt, flagsRun, body⟩ :=
    utf_parts run
  obtain rfl := Result.ok_injective ((arg_at (ins := ins) (k := 1#usize) (x := ms) (by simp [args])).symm.trans cAt)
  obtain rfl := Result.ok_injective ((arg_at (ins := ins) (k := 0#usize) (x := .Label label) (by simp [args])).symm.trans failAt)
  obtain rfl := Result.ok_injective ((arg_at (ins := ins) (k := 3#usize) (x := flagsArg) (by simp [args])).symm.trans flagsAt)
  have sameEnc := encoding_decoded setting site linked encoding flagsRun
  subst sameEnc
  have srcsRead : [FullBeam.Src.reg n].mapM (FullBeam.Src.read s.frame.regs) = some [x] := by
    rw [List.mapM_cons, value]; rfl
  exact LiftRecordFamily.label_prim_site_process edgeArgsRead setting codeFits site stopAt within found
    (by rw [opcode]; cases kind <;> decide) (by rw [opcode]; cases kind <;> decide) dispatch skipZero nonzero
    (fun st e0 ran => utf_edges found opcode ran (by simp [args]) nonzero)
    (notTry label (by simp [args]) nonzero)
    (read_mono readRun site.active)
    (LiftEmissionGrowth.grows_of_keeps fun _ held => (LiftEmissionGrowth.Worker.read _ _ _ _ held _ readRun).2.1)
    (congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read _ _ _ _ _ readRun))
    (LiftEmissionEffects.Worker.read _ _ _ _ _ readRun)
    (arg_at (ins := ins) (k := 4#usize) (x := dst.operand) (by simp [args])) body dstRange aliasFree
    lower_get_utf_label failPc fetched srcsRead
    (fun q same => LiftBitReadPrims.utf_agree runtime _ _ false x same)
    (context_reads setting site linked readRun inRange (src_of_register msDec) value)
    (nextOf rfl) process (LiftRecordFamily.not_malformed_of_step_at fetched srcsRead moves)

/-- **`bs_skip_utf8/16/32` (139, 141, 143) at a frame placement.** -/
theorem skip_utf_decoded
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (kind : UtfBitKind) (op : ins.opcode.val = utfOpcode false kind)
    (below : ∀ arg ∈ ins.args.val, RegisterBelow site.state.lay arg)
    (notTry : ∀ label : U32, ins.args.val[0]? = some (.Label label) → label ≠ 0#u32 → LabelNotTry site label)
    {f : FullBeam.Instr} {l : List FullBeam.Instr}
    (low : Frontend.lowerInstruction site.context s.frame.point.pc ins = some (f :: l))
    (fetched : source.fetch s.frame.point = some (.reference f))
    (nextOf : l = [] → site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    {s' : State World} {events : Trace} (moves : LiftGuard.sourceStep runtime source s = .next events s') :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨label, ms, live, flagsArg, n, pc, enc, args, nonzero, failPc, msDec, encoding, e⟩ :=
    lower_skip_utf kind op low
  obtain ⟨rfl, rfl⟩ := List.cons.inj e
  have opcode := utf_opcode_eq op
  obtain ⟨x, value⟩ := read_one fetched moves
  have inRange := argInRange_of_registerBelow (below ms (by simp [args]))
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨run, skipZero⟩ := bitstring_dispatch_parts found opcode dispatch
  obtain ⟨container, v, readState, failure, flagsArg', post, flags, cAt, readRun, failAt, flagsAt, flagsRun, body⟩ :=
    utf_parts run
  obtain rfl := Result.ok_injective ((arg_at (ins := ins) (k := 1#usize) (x := ms) (by simp [args])).symm.trans cAt)
  obtain rfl := Result.ok_injective ((arg_at (ins := ins) (k := 0#usize) (x := .Label label) (by simp [args])).symm.trans failAt)
  obtain rfl := Result.ok_injective ((arg_at (ins := ins) (k := 3#usize) (x := flagsArg) (by simp [args])).symm.trans flagsAt)
  have sameEnc := encoding_decoded setting site linked encoding flagsRun
  subst sameEnc
  have srcsRead : [FullBeam.Src.reg n].mapM (FullBeam.Src.read s.frame.regs) = some [x] := by
    rw [List.mapM_cons, value]; rfl
  exact LiftEffectSite.label_effect_site edgeArgsRead setting codeFits site stopAt within found
    (by rw [opcode]; cases kind <;> decide) (by rw [opcode]; cases kind <;> decide) dispatch skipZero nonzero
    (fun st e0 ran => utf_edges found opcode ran (by simp [args]) nonzero)
    (notTry label (by simp [args]) nonzero)
    (read_mono readRun site.active)
    (LiftEmissionGrowth.grows_of_keeps fun _ held => (LiftEmissionGrowth.Worker.read _ _ _ _ held _ readRun).2.1)
    (congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read _ _ _ _ _ readRun))
    (LiftEmissionEffects.Worker.read _ _ _ _ _ readRun)
    body lower_skip_utf_label failPc fetched srcsRead
    (fun q same => LiftBitReadPrims.utf_agree runtime _ _ true x same)
    (context_reads setting site linked readRun inRange (src_of_register msDec) value)
    (nextOf rfl) process (LiftRecordFamily.not_malformed_of_step_at fetched srcsRead moves)

end BeamcProofs.Top.LiftBitReadSites
