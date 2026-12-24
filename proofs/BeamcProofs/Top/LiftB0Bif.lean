import BeamcProofs.Top.LiftB0Arms
import BeamcProofs.Top.LiftPrimDispatchSites
import BeamcProofs.Top.LiftAtomSite
import BeamcProofs.Top.LiftF0Sites
import BeamcProofs.Top.LiftDstNames
import BeamcProofs.Sim.BeamToSsa.LiftF0Emit

/-! M1 BIF calls, lift side: `bif1/2/3` (10, 11, 185) and `gc_bif1/2/3` (124, 125, 152) whose
callee is not the specialised `erlang:'+'/'-'/'*'` (those are the arith family) at a frame
placement.

The source lowers each to `.exec (.callBif m f) srcs [dst] fail` (`Frontend.lowerBif`). The lifter
(`lift_bif`) reads the operands (a silent read prefix), takes the failure edge (`fail_edge`: none,
the fail label's trampoline, or the local handler) unless the type analysis proves the call total
(`bif_total`), and emits one `CallBif dst m f args exc` row; the destination is a register-map
write. -/

namespace BeamcProofs.Top.LiftB0Bif

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

variable {World : Type}

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

open private native_call_dispatch_parts named_bif_parts named_bif_operands select_bif_arithmetic
  emit_bif_result from BeamcProofs.Sim.BeamToSsa.LiftLiteral
open private caughtPayload from BeamcProofs.Sim.BeamToSsa.LiftMixed

/-! ### The lifter side -/

/-- **A named BIF call, the dispatch.** For `bif1/2/3` and `gc_bif1/2/3` the dispatcher splits
the arguments (fail, import, operands, destination) and runs `lift_bif`; nothing is skipped. -/
theorem bif_dispatch {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} (found : input.m.code.val[index.val]? = some ins)
    (opcode : LiftLiteral.NamedBifOpcode ins.opcode)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ failure bifArg values dst,
      named_bif_operands (ins.opcode = 124#u16 || ins.opcode = 125#u16 || ins.opcode = 152#u16)
        (alloc.vec.Vec.deref ins.args) = ok (failure, bifArg, values, dst) ∧
      FnLift.lift_bif state input failure bifArg values dst index = ok (.Ok (), after) := by
  obtain ⟨skipped, named⟩ := native_call_dispatch_parts found (.inr opcode) run
  exact ⟨skipped.symm, named_bif_parts opcode named⟩

/-- How the lifter chose the failure edge of a BIF call: none when the type analysis proves it
total, else `fail_edge` (none, the fail label's trampoline, or the local handler). -/
def EdgeChoice (ready : FnLift) (input : LiftInput) (failure : beam.BeamArg) (index : Usize)
    (edge : Option ssa.BlockId) (edged : FnLift) : Prop :=
  (∃ e, FnLift.eff ready index = ok e ∧ e.bif_total = true ∧ edge = none ∧ edged = ready) ∨
    (∃ e, FnLift.eff ready index = ok e ∧ e.bif_total = false ∧
      FnLift.fail_edge ready input failure index = ok (.Ok edge, edged))

/-- **`lift_bif`, its parts.** The import's atoms, the operand reads, the failure edge, then the
result value, the arithmetic choice, one row and the destination write. -/
theorem lift_bif_parts {state after : FnLift} {input : LiftInput} {failure bifArg dst : beam.BeamArg}
    {operands : Slice beam.BeamArg} {index : Usize}
    (run : FnLift.lift_bif state input failure bifArg operands dst index = ok (.Ok (), after)) :
    ∃ (m f : U32) (values : alloc.vec.Vec ssa.ValId) (ready edged : FnLift) (edge : Option ssa.BlockId),
      FnLift.bif_mfa state input bifArg index = ok (.Ok (m, f)) ∧
      FnLift.read_list state input operands index = ok (.Ok values, ready) ∧
      EdgeChoice ready input failure index edge edged ∧
      emit_bif_result edged input m f values edge dst index = ok (.Ok (), after) := by
  unfold FnLift.lift_bif at run
  obtain ⟨mfa, resolved, run⟩ := (bind_eq_ok _ _ _).mp run
  cases mfa with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok mfa =>
    obtain ⟨m, f⟩ := mfa
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨status, ready⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
    cases status with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok values =>
      simp only [uncurry_apply_pair, bind_ok] at run
      obtain ⟨effect, fetched, run⟩ := (bind_eq_ok _ _ _).mp run
      by_cases total : effect.bif_total
      · simp only [total, ite_true] at run
        exact ⟨m, f, values, ready, ready, none, resolved, read, .inl ⟨effect, fetched, total, rfl, rfl⟩, run⟩
      · simp only [total] at run
        obtain ⟨⟨status, withEdge⟩, failEdge, run⟩ := (bind_eq_ok _ _ _).mp run
        cases status with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | Ok edge =>
          simp only [uncurry_apply_pair, bind_ok] at run
          exact ⟨m, f, values, ready, withEdge, edge, resolved, read,
            .inr ⟨effect, fetched, by simpa using total, failEdge⟩, run⟩

/-- The arithmetic choice leaves the compiler state alone. -/
theorem select_state {state ready : FnLift} {input : LiftInput} {m f : U32}
    {args : alloc.vec.Vec ssa.ValId} {edge : Option ssa.BlockId} {chosen : Option ssa.lift.ArithmeticOp}
    (run : select_bif_arithmetic state input m f args edge = ok (ready, chosen)) : ready = state := by
  have finish {op : Option ssa.lift.ArithmeticOp} (h : ok (state, op) = ok (ready, chosen)) : ready = state :=
    (Prod.mk.inj (Result.ok_injective h)).1.symm
  unfold select_bif_arithmetic at run
  by_cases foundEdge : core.option.Option.is_none edge
  · simp only [foundEdge, ite_true] at run
    by_cases two : alloc.vec.Vec.len args = 2#usize
    · simp only [two, ite_true] at run
      obtain ⟨erlang, _, run⟩ := (bind_eq_ok _ _ _).mp run
      by_cases erlangModule : m = erlang
      · simp only [erlangModule, ite_true, lift, bind_ok] at run
        obtain ⟨atom, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨text, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨add, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases add
        · simp only [Bool.false_eq_true, ite_false] at run
          obtain ⟨sub, _, run⟩ := (bind_eq_ok _ _ _).mp run
          cases sub
          · simp only [Bool.false_eq_true, ite_false] at run
            obtain ⟨mul, _, run⟩ := (bind_eq_ok _ _ _).mp run
            cases mul
            · simp only [Bool.false_eq_true, ite_false, bind_ok] at run
              exact finish run
            · simp only [ite_true, bind_ok] at run
              exact finish run
          · exact finish run
        · exact finish run
      · simp only [erlangModule, ite_false] at run
        exact finish run
    · simp only [two, ite_false] at run
      exact finish run
  · simp only [foundEdge] at run
    exact finish run

/-- **The emitted BIF row.** Off the arithmetic specialisation, the result value is fresh, the row
is `CallBif value m f args edge`, and the destination is written in the register map. -/
theorem emit_bif_parts {state after : FnLift} {input : LiftInput} {m f : U32}
    {args : alloc.vec.Vec ssa.ValId} {edge : Option ssa.BlockId} {dst : beam.BeamArg} {index : Usize}
    (run : emit_bif_result state input m f args edge dst index = ok (.Ok (), after))
    (plain : ∀ st ready chosen, select_bif_arithmetic st input m f args edge = ok (ready, chosen) →
      chosen = none) :
    ∃ (value : ssa.ValId) (allocated emitted : FnLift),
      FnLift.new_val state .Term = ok (value, allocated) ∧
      FnLift.emit allocated (.CallBif value m f args edge) = ok emitted ∧
      FnLift.write emitted input dst value index = ok (.Ok (), after) := by
  unfold emit_bif_result at run
  obtain ⟨⟨value, allocated⟩, allocate, run1⟩ := (bind_eq_ok _ _ _).mp run
  try simp only [uncurry_apply_pair] at run1
  obtain ⟨⟨ready, chosen⟩, choose, run2⟩ := (bind_eq_ok _ _ _).mp run1
  try simp only [uncurry_apply_pair] at run2
  have chosenNone := plain _ _ _ choose
  have readyEq := select_state choose
  subst chosenNone
  subst ready
  obtain ⟨ins, build, run3⟩ := (bind_eq_ok _ _ _).mp run2
  try simp only [ssa.lift.bif_instr] at build
  have insEq := (Result.ok_injective build).symm
  subst insEq
  obtain ⟨emitted, emitRun, run4⟩ := (bind_eq_ok _ _ _).mp run3
  exact ⟨value, allocated, emitted, allocate, emitRun, run4⟩

/-- With a failure edge the lifter makes no arithmetic choice: the row is the call. -/
theorem select_with_edge {state ready : FnLift} {input : LiftInput} {m f : U32}
    {args : alloc.vec.Vec ssa.ValId} {old : ssa.BlockId} {chosen : Option ssa.lift.ArithmeticOp}
    (run : select_bif_arithmetic state input m f args (some old) = ok (ready, chosen)) : chosen = none := by
  unfold select_bif_arithmetic at run
  have occupied : core.option.Option.is_none (some old) = false := rfl
  simp only [occupied, Bool.false_eq_true, ite_false] at run
  exact (Prod.mk.inj (Result.ok_injective run)).2.symm

/-- **The emitted row, whatever it is**: a fresh result value, one row, the destination write; with a failure edge
the row is the call. -/
theorem emit_bif_row {state after : FnLift} {input : LiftInput} {m f : U32}
    {args : alloc.vec.Vec ssa.ValId} {edge : Option ssa.BlockId} {dst : beam.BeamArg} {index : Usize}
    (run : emit_bif_result state input m f args edge dst index = ok (.Ok (), after)) :
    ∃ (value : ssa.ValId) (allocated emitted : FnLift) (row : ssa.SsaInstr),
      FnLift.new_val state .Term = ok (value, allocated) ∧
      FnLift.emit allocated row = ok emitted ∧
      FnLift.write emitted input dst value index = ok (.Ok (), after) ∧
      (∀ old, edge = some old → row = .CallBif value m f args (some old)) := by
  unfold emit_bif_result at run
  obtain ⟨⟨value, allocated⟩, allocate, run⟩ := (bind_eq_ok _ _ _).mp run
  try simp only [uncurry_apply_pair] at run
  obtain ⟨⟨ready, chosen⟩, choose, run⟩ := (bind_eq_ok _ _ _).mp run
  try simp only [uncurry_apply_pair] at run
  have readyEq := select_state choose
  subst ready
  obtain ⟨row, build, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨emitted, emitRun, writeRun⟩ := (bind_eq_ok _ _ _).mp run
  refine ⟨value, allocated, emitted, row, allocate, emitRun, writeRun, ?_⟩
  rintro old rfl
  obtain rfl := select_with_edge choose
  simp only [ssa.lift.bif_instr] at build
  exact (Result.ok_injective build).symm

/-! ### The target row -/

/-- The edge-free `CallBif` row is linked as the import call of its BIF, keeping the result in the
destination value's slot. -/
theorem callBif_lowered {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {d : ssa.ValId} {m n : U32} {args : alloc.vec.Vec ssa.ValId}
    {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr (.ofProgram core) f base entry (.CallBif d m n args none)
      (CoreToFullSsa.programLink core funIndex) = some body) :
    body = .reference (.control (.callImport m.val n.val (args.val.map (CoreToFullSsa.operand entry))
      (.keep (CoreToFullSsa.slot entry d)))) := by
  cases program with
  | reference old =>
    simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.callEdge, CoreToFullSsa.instr] at lowered
    exact lowered.symm
  | extended tables code =>
    simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, CoreToFullSsa.callEdge, CoreToFullSsa.instr] at lowered
    exact lowered.symm

/-! ### Route 1: no failure edge -/

/-- **A `bif`/`gc_bif` call the lifter emits without a failure edge, returning, at a frame
placement.** The source reads the operands and calls the BIF; the target runs the operand prefix
and the linked import call (`LocalStepSite.bifImport`). The source instruction may be any primitive `sop` that
runs as that call does (`runs`). -/
theorem bif_import_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : LiftHopGeneric.RealLift core} {s t : State World}
    (setting : LiftHopGeneric.Setting runtime core real program source)
    (site : FramePlacement core s.frame t.frame)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : LiftLiteral.NamedBifOpcode ins.opcode)
    {failure bifArg : beam.BeamArg} {operandArgs : Slice beam.BeamArg} {dst : LiftFrame.Register}
    {dstArg : beam.BeamArg} (dstNames : LiftDstNames.Names dstArg dst)
    (split : named_bif_operands (ins.opcode = 124#u16 || ins.opcode = 125#u16 || ins.opcode = 152#u16)
      (alloc.vec.Vec.deref ins.args) = ok (failure, bifArg, operandArgs, dstArg))
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (inRange : ∀ a ∈ operandArgs.val, LiftReadPrefix.ArgInRange site.state a)
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    {sop : Prim} {m f : Nat} {srcs : List FullBeam.Src} {values : List FullVal} {fail : Option Nat}
    (fetched : source.fetch s.frame.point = some (.reference (.exec sop srcs [dst.beamSlot] fail)))
    (sources : ∀ (i : Nat) (arg : beam.BeamArg), operandArgs.val[i]? = some arg →
      ∃ src x, site.context.src arg = some src ∧ src.read s.frame.regs = some x ∧ values[i]? = some x)
    (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (runs : sop.eval runtime s.currentModule s.process values =
      (Prim.callBif m f).eval runtime s.currentModule s.process values)
    (width : values.length = operandArgs.val.length)
    (mfa : ∀ mg fg, FnLift.bif_mfa site.state site.lifted.input bifArg site.bytecode = ok (.Ok (mg, fg)) →
      mg.val = m ∧ fg.val = f)
    (plain : ∀ st ready chosen (args : alloc.vec.Vec ssa.ValId) (edge : Option ssa.BlockId) (mg fg : U32),
      args.val.length = operandArgs.val.length → mg.val = m → fg.val = f →
      select_bif_arithmetic st site.lifted.input mg fg args edge = ok (ready, chosen) → chosen = none)
    (edgeless : ∀ ready edge edged, ready.hstack = site.state.hstack →
      FnLift.eff ready site.bytecode = FnLift.eff site.state site.bytecode →
      EdgeChoice ready site.lifted.input failure site.bytecode edge edged → edge = none ∧ edged = ready)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (targetBuiltin : program.tables.exports m f values.length = .builtin)
    (notApply : runtime.isApply m f values.length = false)
    {outcome : BifOutcome} {world : World} {bifTrace : Trace}
    (invoked : runtime.bifCall s.process s.currentModule m f values = (outcome, world, bifTrace))
    (raiseClear : ∀ exc, outcome = .raised exc → fail = none ∧ s.frame.handlers = [] ∧ t.frame.handlers = []) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  have projected := setting.links
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨rowsFit, typesKept, litsKept, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  obtain ⟨skipZero, failure', bifArg', operandArgs', dst', split', lifted⟩ := bif_dispatch found opcode dispatch
  rw [split] at split'
  obtain ⟨rfl, rfl, rfl, rfl⟩ : failure = failure' ∧ bifArg = bifArg' ∧ operandArgs = operandArgs' ∧
      dstArg = dst' := by
    have := Result.ok_injective split'
    simp only [Prod.mk.injEq] at this
    exact this
  obtain ⟨mg, fg, vals, ready, edged, edge, mfaRun, readRun, choice, emitRun⟩ := lift_bif_parts lifted
  have valsWidth : vals.val.length = operandArgs.val.length :=
    LiftF0Rows.read_list_length _ _ _ _ _ readRun vals rfl
  have readEarly := readRun
  unfold FnLift.read_list at readEarly
  have stackEarly : ready.hstack = site.state.hstack :=
    (LiftReadPrefix.read_list_loop_mono site.state _ _ _ _ _ operandArgs site.bytecode _ _ site.active
      readEarly).fields.2.2.2.2.1
  have tablesRead := LiftEmissionEffects.Worker.read_list _ _ _ _ _ readRun
  have effSame : FnLift.eff ready site.bytecode = FnLift.eff site.state site.bytecode := by
    have start : ready.fi.start = site.state.fi.start := congrArg (fun x => x.1) tablesRead
    have effs : ready.effs = site.state.effs := congrArg (fun x => x.2.1) tablesRead
    unfold FnLift.eff
    rw [start, effs]
  obtain ⟨rfl, edgedEq⟩ := edgeless _ _ _ stackEarly effSame choice
  subst edged
  obtain ⟨mEq, fEq⟩ := mfa mg fg mfaRun
  subst mEq fEq
  obtain ⟨d, allocated, emitted, allocate, emitRun', writeRun⟩ :=
    emit_bif_parts emitRun (fun st rd ch run => plain st rd ch vals none mg fg valsWidth rfl rfl run)
  -- the operand reads
  unfold FnLift.read_list at readRun
  have readMono := LiftReadPrefix.read_list_loop_mono site.state _ _ _ _ _ operandArgs site.bytecode _ _
    site.active readRun
  obtain ⟨rowF, rowAtF, grownF⟩ := readMono.row _ site.prefixAt
  have readyActive : ready.cur = some site.current := readMono.fields.2.2.1.trans site.active
  -- the value, the row and the write
  obtain ⟨regsR, layR, curR, bendR, hstackR, litBaseR⟩ := readMono.fields
  have allocFields : allocated = { ready with val_types := allocated.val_types } :=
    LiftRegisters.value_allocation_shape allocate
  have allocLen : allocated.val_types.val.length = ready.val_types.val.length + 1 := by
    have h1 := allocate
    unfold FnLift.new_val at h1
    obtain ⟨types, pushed, h1⟩ := (bind_eq_ok _ _ _).mp h1
    obtain ⟨_, _, h1⟩ := (bind_eq_ok _ _ _).mp h1
    simp only [lift, bind_ok] at h1
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
    rw [BeamcProofs.Ssa.push_ok _ _ _ pushed]
    simp
  obtain ⟨emitShape, emitRow⟩ := LiftLiteral.emit_fields emitRun'
  have allocCur : allocated.cur = some site.current := by rw [allocFields]; exact readyActive
  rw [allocCur] at emitRow
  obtain ⟨rowA, instrsN, rowAAt, emittedBlocks, instrsEq⟩ := emitRow
  have rowAEq : rowA = rowF := by
    have blocksEq : allocated.blocks = ready.blocks := by rw [allocFields]
    rw [blocksEq, rowAtF] at rowAAt
    exact (Option.some.inj rowAAt).symm
  subst rowA
  have emittedLay : emitted.lay = site.state.lay := by rw [emitShape, allocFields]; exact layR
  have emittedRegs : emitted.regs = site.state.regs := by rw [emitShape, allocFields]; exact regsR
  have dstRangeE : dst.inRange emitted := by
    cases dst <;> simpa only [LiftFrame.Register.inRange, emittedLay] using dstRange
  have sizedE : LiftFrame.RegistersSized emitted := by
    have w := site.registerWidth
    unfold LiftFrame.RegistersSized at w ⊢
    rw [emittedRegs, emittedLay]; exact w
  rw [dstNames.write] at writeRun
  obtain ⟨writeShape, writeRegs⟩ := LiftF0Sites.write_register dstRangeE sizedE writeRun
  have afterTypes : after.val_types = allocated.val_types := by rw [writeShape, emitShape]
  have readyBelow : ready.val_types.val.length < 2 ^ 32 := by
    have := valuesFit
    rw [afterTypes] at this
    omega
  obtain ⟨_, allocTypes, dVal⟩ := LiftReadPrefix.new_val_shape allocate readyBelow
  -- the row the dispatch leaves
  let nextRow : ssa.SsaBlock := { rowF with instrs := instrsN }
  have nextAt : after.blocks.val[site.current.val]? = some nextRow := by
    have inside : site.current.val < allocated.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAAt).1
    rw [writeShape]
    change emitted.blocks.val[site.current.val]? = _
    rw [emittedBlocks, List.getElem?_set_self inside]
  have afterActive : after.cur = some site.current := by
    rw [writeShape]; change emitted.cur = _; rw [emitShape]; exact allocCur
  have instrsVal : instrsN.val = rowF.instrs.val ++ [.CallBif d mg fg vals none] := instrsEq
  -- the row in the retained function
  obtain ⟨next, nextIdx, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨final, atFinal, _, finalBody⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have laterF : rowF.instrs.val <+: site.original.instrs.val :=
    (show rowF.instrs.val <+: nextRow.instrs.val by
      change rowF.instrs.val <+: instrsN.val
      rw [instrsVal]; exact List.prefix_append _ _).trans finalBody
  have typesF : ready.val_types.val <+: site.fn.val_types.val := by
    have : ready.val_types.val <+: after.val_types.val := by
      rw [afterTypes, allocTypes]; exact List.prefix_append _ _
    exact this.trans typesKept
  have litsF : ready.new_lits.val <+: site.lifted.emitted.new_lits.val := by
    have : after.new_lits = ready.new_lits := by rw [writeShape, emitShape, allocFields]
    rw [← this]; exact litsKept
  -- the operand prefix
  dsimp only at readRun
  obtain ⟨readyT, setup, doneT, targetRead, _⟩ :=
    LiftReadPrefix.read_list_loop_prefix site projected unique fits operandArgs sources width inRange linked
      rowAtF laterF typesF litsF _ site.state site.prefixRow t
      (alloc.vec.Vec.with_capacity ssa.ValId (Slice.len operandArgs)) 0#usize rfl (by simp)
      (LiftReadPrefix.ReadDone.start site) (by simp [alloc.vec.Vec.with_capacity])
      (by simp [alloc.vec.Vec.with_capacity]) readRun
  -- the linked import call
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  have inOriginal : site.original.instrs.val[site.prefixRow.instrs.val.length +
      (rowF.instrs.val.length - site.prefixRow.instrs.val.length)]? = some (.CallBif d mg fg vals none) := by
    have grownLen := grownF.length_le
    obtain ⟨suffix, complete⟩ := finalBody
    rw [Nat.add_sub_cancel' grownLen, ← complete]
    change (instrsN.val ++ suffix)[rowF.instrs.val.length]? = _
    rw [instrsVal]
    simp
  obtain ⟨body, lowered, atCode⟩ := site.fetch_data_instruction projected located fits inOriginal
    (by simp [ssa.verify.instr_edge])
  rw [callBif_lowered lowered] at atCode
  have targetAt : program.fetch readyT.frame.point = some (.reference (.control (.callImport mg.val fg.val
      (vals.val.map (CoreToFullSsa.operand site.entry.params.val))
      (.keep (CoreToFullSsa.slot site.entry.params.val d))))) := by
    rw [doneT.point]; exact atCode
  have sameModule : s.currentModule = readyT.currentModule := by
    show s.frame.point.modAtom = readyT.frame.point.modAtom
    rw [doneT.point, site.sourceMod, site.functionMod, site.targetPc]
  cases outcome
  case raised exc =>
    obtain ⟨rfl, sourceClear, targetClear⟩ := raiseClear exc rfl
    exact ⟨none, .bifImportRaise fetched srcsRead runs setup targetAt targetRead sameModule targetBuiltin sourceClear
      targetClear invoked notApply⟩
  rename_i value
  have written : s.frame.regs.writeMany [dst.beamSlot] [value] = some (s.frame.regs.write dst.beamSlot value) := rfl
  -- the successor placement
  have handlersReady : FrameHandlersAgree site.context site.state s.frame readyT.frame := by
    have h := site.handlers
    obtain ⟨readHandlers, readCaught⟩ := doneT.handlersTarget
    unfold FrameHandlersAgree at h ⊢
    refine ⟨h.1, by rw [readHandlers]; exact h.2.1, ?_⟩
    have h3 := h.2.2
    simp only [caughtPayload] at h3 ⊢
    rw [readCaught]
    exact h3
  have layoutA : after.lay = site.state.lay := by rw [writeShape]; exact emittedLay
  have liftSame : dst.liftSlot emitted = dst.liftSlot site.state := by
    cases dst <;> simp only [LiftFrame.Register.liftSlot, emittedLay]
  have writtenRegs : after.regs.val = ready.regs.val.set (dst.liftSlot site.state) (some d) := by
    rw [writeRegs, emittedRegs, liftSame, regsR]
  have stackA : after.hstack = site.state.hstack := by
    rw [writeShape]; change emitted.hstack = _; rw [emitShape, allocFields]; exact hstackR
  have targetPcA : readyT.advance.frame.point =
      { t.frame.point with pc := t.frame.point.pc + (nextRow.instrs.val.length - site.prefixRow.instrs.val.length) } := by
    have grownLen := grownF.length_le
    have lenN : nextRow.instrs.val.length = rowF.instrs.val.length + 1 := by
      change instrsN.val.length = _; rw [instrsVal]; simp
    show { readyT.frame.point with pc := readyT.frame.point.pc + 1 } = _
    rw [doneT.point, lenN]
    simp only
    congr 1
    omega
  have resume := LiftPrimDispatchSites.FramePlacement.prim_write_successor (value := value) site doneT stopAt
    within dispatch nextIdx afterActive nextAt (by rw [nextIdx, skipZero]; exact nextPc) targetPcA dstRange
    aliasFree layoutA writtenRegs stackA (by rw [dVal]) handlersReady
  exact ⟨none, .placed site (.bifImport fetched srcsRead runs setup targetAt targetRead sameModule targetBuiltin
    invoked written resume notApply)⟩

end BeamcProofs.Top.LiftB0Bif
