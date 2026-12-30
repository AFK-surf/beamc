import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftRelocMisc
import BeamcProofs.Top.LiftBitReadDecode
import BeamcProofs.Top.LiftFloatSites
import BeamcProofs.Top.LiftHopSharedFacts

/-! # `bs_init_writable` at a frame placement (F5: 133)

The source writes an empty bitstring to `x0`. The lifter reads `x0` (a size hint), emits
`BsInitWritable`, forgets every X register and binds `x0` to the result; the linked row builds an empty
bitstring and ignores the hint. The source keeps the other X registers: the lifter just stops tracking
them, so the register relation asks nothing of them.
-/

namespace BeamcProofs.Top.LiftBitInitSite

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftExecOutcome
open BeamcProofs.Top.LiftReadPrefix
open BeamcProofs.Top.LiftBitReadDecode
open BeamcProofs.Top.LiftFloatSites (set_instr_edge_prim_none)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open private evalIndependent from BeamcProofs.Spec.FullPrim
open private miscBody miscUnit rewriteX0 misc_dispatch_eq from BeamcProofs.Sim.BeamToSsa.LiftRelocMisc

set_option maxHeartbeats 2000000

variable {World : Type} {funIndex : Option CoreToFullSsa.FunIndexTable}

/-- `clobber_x`, then `x0` bound to the result. -/
theorem keep_x0_parts {state after : FnLift} {dst : ssa.ValId}
    (run : LiftLiteral.keepX0 state dst () = ok (.Ok (), after)) :
    ∃ cleared, FnLift.clobber_x state = ok cleared ∧
      after = { cleared with regs := cleared.regs.set 0#usize (some dst) } := by
  unfold LiftLiteral.keepX0 at run
  obtain ⟨cleared, clearRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, write⟩, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ indexed
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨cleared, clearRun, rfl⟩

/-- The `BsInitWritable` row builds an empty bitstring from no operand. -/
theorem lower_init_writable_row {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {argsV dsts : alloc.vec.Vec ssa.ValId} {rowBody : LiftSsaExt.Block}
    (lowered : program.lowerInstr (.ofProgram core) f base entry (.Prim dsts .BsInitWritable argsV none)
      (CoreToFullSsa.programLink core funIndex) = some rowBody) :
    rowBody = .reference (.prim ⟨.bsCreateBin [], [], dsts.val.map (CoreToFullSsa.slot entry), none⟩) := by
  cases program with
  | reference old =>
    simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  | extended tables code =>
    simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, CoreToFullSsa.instr, CoreToFullSsa.prim,
      LiftSsaExt.primitiveWithOperands, LiftSsaExt.prim, CoreToFullSsa.Internal.continuation, primitiveBlock,
      LiftSsaExt.rawFailure, LiftSsaExt.callEdge] at lowered
    exact lowered.symm

/-- **A row that rewrites `x0`** (`rewriteX0`) at a frame placement: the lifter reads `x0`, emits one primitive on it,
forgets every X register and binds `x0` to the result. Every layout holds `x0` (`layoutWide`). -/
theorem rewrite_x0_site
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source)
    (site : FramePlacement core s.frame t.frame)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop) {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (skipZero : skip = 0#usize) {op : ssa.PrimOp}
    (body : rewriteX0 site.state site.lifted.input op site.bytecode = ok (.Ok (), after))
    {top : Prim} {tops : ssa.ValId → List FullSsa.Operand}
    (lowerOf : ∀ (v : ssa.ValId) (dsts : alloc.vec.Vec ssa.ValId) (rowBody : LiftSsaExt.Block),
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op (LiftLiteral.oneValue v) none) (CoreToFullSsa.programLink core real.funTable) = some rowBody →
      rowBody = .reference (.prim ⟨top, tops v, dsts.val.map (CoreToFullSsa.slot site.entry.params.val), none⟩))
    {sop : Prim} {srcs : List FullBeam.Src} {values : List FullVal} {value : FullVal}
    (fetched : source.fetch s.frame.point = some (.reference (.exec sop srcs [0] none)))
    (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (evalS : sop.eval runtime s.currentModule s.process values = .values [value] s.process [])
    (targetReads : ∀ v : ssa.ValId, site.state.regs.val[0]? = some (some v) →
      ∃ tvalues, (tops v).mapM (FullSsa.Operand.read t.frame.regs) = some tvalues ∧
        (LiftSsaExt.Primitive.reference top).eval runtime t.currentModule t.process tvalues =
          .values [value] t.process [])
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 }) :
    ExecOutcome runtime source program core s t := by
  have projected := setting.links
  have fits := site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  have oneX : 0 < site.state.lay.nx.val := lt_of_lt_of_le (show 0 < 3 by decide)
    (layoutWide runtime core real program source s.frame t.frame setting site)
  unfold rewriteX0 at body
  obtain ⟨vId, st1, valueRun, body⟩ := LiftLiteral.lift_continue_success body
  unfold LiftLiteral.checkedStep at valueRun
  obtain ⟨status, valueRead, valueRun⟩ := (bind_eq_ok _ _ _).mp valueRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective valueRun)
  obtain ⟨tvalues, targetRead, evalT⟩ := targetReads vId (reg_val_binding valueRead)
  obtain ⟨⟨d, emitted⟩, primRun, keepRun⟩ := (bind_eq_ok _ _ _).mp body
  obtain ⟨cleared, clearRun, writeShape⟩ := keep_x0_parts keepRun
  -- the primitive, as `new_val` then one row
  unfold FnLift.prim1 at primRun
  obtain ⟨⟨d', allocated⟩, allocate, primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain ⟨instruction, made, primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain ⟨emitted', emitRun', primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain ⟨hd, he⟩ := Prod.mk.inj (Result.ok_injective primRun)
  subst hd he
  obtain ⟨dsts, rfl, dstsVal⟩ := LiftControl.result_primitive_spec made
  -- growth through the dispatch
  obtain ⟨rowsFit, typesKept, litsKept, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  have wideOf : ∀ st : FnLift, LiftEmissionGrowth.Names (2 ^ 32) (LiftEmissionGrowth.count st) st.regs.val := by
    intro st _ v _
    have : v.val < 2 ^ 32 := by scalar_tac
    omega
  have heldOf : ∀ st : FnLift, LiftEmissionGrowth.Keeps (2 ^ 32) st st := fun st =>
    ⟨rfl, le_refl _, .refl _, ⟨wideOf st, rfl⟩, rfl, rfl, LiftEmissionGrowth.frozen_refl _, List.prefix_rfl,
      List.prefix_rfl⟩
  have allocPost := LiftEmissionGrowth.Worker.new_val _ _ (heldOf site.state) _ allocate
  have emitPost := LiftEmissionGrowth.Worker.emit _ _ allocPost.2.1 _ emitRun'
  have allocFields : allocated = { site.state with val_types := allocated.val_types } :=
    LiftRegisters.value_allocation_shape allocate
  obtain ⟨emitShape, emitRow⟩ := LiftLiteral.emit_fields emitRun'
  have allocCur : allocated.cur = some site.current := by
    rw [allocFields]; exact site.active
  rw [allocCur] at emitRow
  obtain ⟨rowA, instrsN, rowAAt, emittedBlocks, instrsEq⟩ := emitRow
  have rowAEq : rowA = site.prefixRow := by
    have blocksEq : allocated.blocks = site.state.blocks := by rw [allocFields]
    rw [blocksEq, site.prefixAt] at rowAAt
    exact (Option.some.inj rowAAt).symm
  subst rowA
  have emittedLay : emitted'.lay = site.state.lay := by
    rw [emitShape, allocFields]
  have emittedRegs : emitted'.regs = site.state.regs := by
    rw [emitShape, allocFields]
  obtain ⟨clearShape, clearLen, clearKept, clearX⟩ := LiftFrame.clobber_x_fields clearRun
  have afterTypes : after.val_types = emitted'.val_types := by rw [writeShape, clearShape]
  have stateBelow : site.state.val_types.val.length < 2 ^ 32 := by
    have c2 := emitPost.2.1
    have c1 := allocPost.2.2.1
    have c3 := typesKept.length_le
    rw [afterTypes] at c3
    have c4 := site.lifted.values_fit (List.prefix_refl _)
    simp only [LiftEmissionGrowth.count] at c1 c2
    omega
  obtain ⟨_, allocTypes, dVal⟩ := LiftReadPrefix.new_val_shape allocate stateBelow
  let nextRow : ssa.SsaBlock := { site.prefixRow with instrs := instrsN }
  have nextAt : after.blocks.val[site.current.val]? = some nextRow := by
    have inside : site.current.val < allocated.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAAt).1
    have sameBlocks : after.blocks = emitted'.blocks := by rw [writeShape, clearShape]
    rw [sameBlocks]
    rw [emittedBlocks, List.getElem?_set_self inside]
  have afterActive : after.cur = some site.current := by
    have sameCur : after.cur = emitted'.cur := by rw [writeShape, clearShape]
    rw [sameCur, emitShape]; exact allocCur
  have instrsVal : instrsN.val = site.prefixRow.instrs.val ++
      [.Prim dsts op (LiftLiteral.oneValue vId) none] :=
    instrsEq
  obtain ⟨next, nextIdx, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨final, atFinal, _, finalBody⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have primAt : site.original.instrs.val[site.prefixRow.instrs.val.length + 0]? =
      some (.Prim dsts op (LiftLiteral.oneValue vId) none) := by
    obtain ⟨suffix, complete⟩ := finalBody
    rw [Nat.add_zero, ← complete]
    change (instrsN.val ++ suffix)[site.prefixRow.instrs.val.length]? = _
    rw [instrsVal]
    simp
  obtain ⟨ids, updated, rowBody, step, _, lowered, atCode⟩ :=
    LiftB0BifCaught.FramePlacement.installed_at site projected located fits primAt
  obtain rfl := set_instr_edge_prim_none step
  have shape := lowerOf _ _ _ lowered
  rw [show dsts.val.map (CoreToFullSsa.slot site.entry.params.val) =
    [CoreToFullSsa.slot site.entry.params.val d'] by rw [dstsVal]; rfl] at shape
  subst shape
  have targetAtPc : program.fetch t.frame.point = some (.reference (.prim ⟨top,
      tops vId, [CoreToFullSsa.slot site.entry.params.val d'], none⟩)) := by
    simpa only [Nat.add_zero] using atCode
  -- the registers: the X bank is dropped, then `x0` holds the new value
  let dropped : FnLift := { site.state with regs := cleared.regs }
  have clearedLen : cleared.regs.val.length = site.state.regs.val.length := by rw [clearLen, emittedRegs]
  have droppedX : ∀ i < site.state.lay.nx.val, cleared.regs.val[i]? = some none := fun i lt =>
    clearX i (by rw [emittedLay]; exact lt)
  have droppedKept : ∀ i, site.state.lay.nx.val ≤ i → cleared.regs.val[i]? = site.state.regs.val[i]? := fun i le => by
    rw [clearKept i (by rw [emittedLay]; exact le), emittedRegs]
  have droppedAgree : LiftFrame.RegistersAgree dropped site.entry.params.val s.frame.regs t.frame.regs := by
    obtain ⟨xs, ys, dxs, dys, fs, dfs⟩ := site.registers
    refine ⟨fun i lt id at_ => ?_, fun i lt id at_ => ?_, fun i lt id at_ => ?_, fun i lt id at_ => ?_,
      fun i lt id at_ => ?_, fun i lt id at_ => ?_⟩
    · have none_ := droppedX i lt
      exact absurd (at_.symm.trans none_) (by simp)
    · exact ys i lt id ((droppedKept _ (Nat.le_add_right _ _)).symm.trans at_)
    · have none_ := droppedX i lt
      exact absurd (at_.symm.trans none_) (by simp)
    · exact dys i lt id ((droppedKept _ (Nat.le_add_right _ _)).symm.trans at_)
    · exact fs i lt id ((droppedKept _ (by omega)).symm.trans at_)
    · exact dfs i lt id ((droppedKept _ (by omega)).symm.trans at_)
  have droppedBelow : RegistersBelow dropped := by
    intro i id at_
    by_cases lt : i < site.state.lay.nx.val
    · exact absurd (at_.symm.trans (droppedX i lt)) (by simp)
    · exact (ReadDone.start site).below i id ((droppedKept i (by omega)).symm.trans at_)
  have droppedSized : LiftFrame.RegistersSized dropped := by
    have w := site.registerWidth
    unfold LiftFrame.RegistersSized at w ⊢
    show cleared.regs.val.length = _ ∧ cleared.regs.val.length ≤ _
    rw [clearedLen]; exact w
  have layoutA : after.lay = dropped.lay := by
    have : after.lay = emitted'.lay := by rw [writeShape, clearShape]
    rw [this]; exact emittedLay
  have writtenRegs :
      after.regs.val = dropped.regs.val.set ((LiftFrame.Register.x 0#u32).liftSlot dropped) (some d') := by
    rw [writeShape]
    simp [dropped, LiftFrame.Register.liftSlot]
  have stackA : after.hstack = site.state.hstack := by
    have : after.hstack = emitted'.hstack := by rw [writeShape, clearShape]
    rw [this, emitShape, allocFields]
  have freshD : dropped.val_types.val.length ≤ d'.val := by rw [dVal]
  have agree := LiftPrimDispatchSites.registers_write_fresh (value := value) (dst := .x 0#u32)
    (show (LiftFrame.Register.x 0#u32).inRange dropped by
      show (0#u32 : U32).val < site.state.lay.nx.val; exact oneX)
    (by simp [LiftFrame.Register.unaliased]) layoutA writtenRegs droppedSized droppedBelow freshD droppedAgree
  have targetPcA : t.advance.frame.point =
      { t.frame.point with
        pc := t.frame.point.pc + (nextRow.instrs.val.length - site.prefixRow.instrs.val.length) } := by
    have lenN : nextRow.instrs.val.length = site.prefixRow.instrs.val.length + 1 := by
      change instrsN.val.length = _; rw [instrsVal]; simp
    show { t.frame.point with pc := t.frame.point.pc + 1 } = _
    rw [lenN]
    simp only
    congr 1
    omega
  have sizedA : LiftFrame.RegistersSized after := by
    have w := droppedSized
    unfold LiftFrame.RegistersSized at w ⊢
    rw [writtenRegs, List.length_set, layoutA]; exact w
  have resume : FrameSite core (s.advance.withRegs (s.frame.regs.write 0 value)).frame
      (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot site.entry.params.val d') value)).frame :=
    ⟨site.advance stopAt within dispatch nextIdx afterActive nextAt (by rw [nextIdx, skipZero]; exact nextPc)
      rfl targetPcA agree sizedA (LiftPrimDispatchSites.handlers_advance site.handlers stackA)⟩
  exact .ofValues fetched srcsRead evalS rfl ⟨_, .placed site (.fallibleValues fetched srcsRead evalS rfl
    (LiftBranchTrace.Prefix.refl runtime program t) targetAtPc (.inl ⟨none, .reference _ _ _ _⟩) targetRead evalT
    rfl process (by simp [FullSsa.bindResults]) resume)⟩

/-- **`bs_init_writable` (133) at a frame placement.** -/
theorem init_writable_decoded
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source)
    (site : FramePlacement core s.frame t.frame)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (op : ins.opcode.val = 133)
    {f : FullBeam.Instr} {l : List FullBeam.Instr}
    (low : Frontend.lowerInstruction site.context s.frame.point.pc ins = some (f :: l))
    (fetched : source.fetch s.frame.point = some (.reference f))
    (nextOf : l = [] → site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 }) :
    ExecOutcome runtime source program core s t := by
  obtain ⟨-, e⟩ := lower_init_writable op low
  obtain ⟨rfl, rfl⟩ := List.cons.inj e
  have opcode : ins.opcode = LiftLiteral.miscOpcode .initWritable := UScalar.eq_of_val_eq (by rw [op]; rfl)
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have run := dispatch
  rw [misc_dispatch_eq .initWritable site.state site.lifted.input found opcode (fun h => by cases h)] at run
  simp only [miscBody, miscUnit] at run
  obtain ⟨⟨⟩, final, body, finished⟩ := LiftLiteral.lift_continue_success run
  obtain ⟨skipEq, finalEq⟩ := Prod.mk.inj (Result.ok_injective finished)
  subst final
  have skipZero : skip = 0#usize := by cases skipEq; rfl
  let value : FullVal := .bitstring ⟨[]⟩
  exact rewrite_x0_site setting site stopAt within dispatch skipZero body (tops := fun _ => [])
    (fun _ _ _ lowered => lower_init_writable_row lowered) (srcs := [.lit value]) (values := [value]) (value := value)
    fetched rfl (by simp [Prim.eval, evalIndependent]) (fun _ _ => ⟨[], rfl, by
      simp [LiftSsaExt.Primitive.eval, Prim.eval, evalIndependent, BinSegment.build, value]⟩) (nextOf rfl) process

end BeamcProofs.Top.LiftBitInitSite
