import BeamcProofs.Sim.BeamToSsa.LiftRecvSites

/-! G4 `receive`: `send` (20) with no handler whose runtime send raises (`badarg` on a bad
destination). Both sides raise the runtime's exception with the same process. -/

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Sim.BeamToSsa.LiftRecv

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents)
open LiftMixed

variable {World : Type}

open private evalIndependent from BeamcProofs.Spec.FullPrim

/-- **`send` (opcode 20) with no handler, raising, at a placed pair.** The runtime send raises;
the source and the target raise the same exception unprotected (`ContinuingSite.raising`). -/
theorem send_raised_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World} (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {ins : beam.BeamInstr} (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 20#u16)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (typesFit : site.state.val_types.val.length < 2 ^ 32)
    (wide : 2 ≤ site.state.lay.nx.val)
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (clear : s.frame.handlers = []) (uncaught : s.frame.caught = none)
    (sourceAt : source.fetch s.frame.point = some (.reference (.exec .send [.reg 0, .reg 1] [0])))
    {pidV msgV : FullVal} (vpid : s.frame.regs 0 = some pidV) (vmsg : s.frame.regs 1 = some msgV)
    {exception : Exception} {beamProcess : Process World} {left : Trace}
    (evaluated : Prim.eval runtime s.currentModule s.process .send [pidV, msgV] =
      .failed exception beamProcess left) :
    ContinuingSite runtime source program core s t := by
  have empty := hstack_empty_of_clear site.handlers clear uncaught
  obtain ⟨rfl, pid, msg, dst, allocated, emitted, cleared, old, write, r0, r1, allocRun, emitRun, clear', indexed,
    afterEq⟩ := send_parts bytecode opcode dispatch empty
  have b0 := BeamcProofs.Top.LiftReadPrefix.reg_val_binding r0
  have b1 := BeamcProofs.Top.LiftReadPrefix.reg_val_binding r1
  obtain ⟨allocatedShape, _, _⟩ := BeamcProofs.Top.LiftReadPrefix.new_val_shape allocRun typesFit
  obtain ⟨emittedShape, emittedBlocks⟩ := LiftLiteral.emit_fields emitRun
  obtain ⟨clearedShape, _, _, _⟩ := LiftFrame.clobber_x_fields clear'
  have allocatedCur : allocated.cur = site.state.cur := by rw [allocatedShape]
  have allocatedBlocks : allocated.blocks = site.state.blocks := by rw [allocatedShape]
  rw [allocatedCur, site.active] at emittedBlocks
  obtain ⟨original, instrs, found, updated, appended⟩ := emittedBlocks
  rw [allocatedBlocks, site.prefixAt] at found
  obtain rfl := Option.some.inj found
  have nextAt : after.blocks.val[site.current.val]? = some { site.prefixRow with instrs } := by
    rw [afterEq, clearedShape, updated, allocatedBlocks]
    simp [(List.getElem?_eq_some_iff.mp site.prefixAt).1]
  have sized := site.registerWidth
  let entry := site.entry.params.val
  have a0 := site.registers.1 0 (by omega) pid b0
  have a1 := site.registers.1 1 (by omega) msg b1
  have targetRead : [CoreToFullSsa.operand entry pid, CoreToFullSsa.operand entry msg].mapM
      (FullSsa.Operand.read t.frame.regs) = some [pidV, msgV] := by
    simp only [List.mapM_cons, List.mapM_nil, CoreToFullSsa.operand, FullSsa.Operand.read]
    rw [← a0, ← a1, vpid, vmsg]
    rfl
  have lowered : CoreToFullSsa.instr site.fn site.base entry (.Send dst pid msg false)
      (CoreToFullSsa.programLink core) =
      some (.prim ⟨.send, [CoreToFullSsa.operand entry pid, CoreToFullSsa.operand entry msg],
        [CoreToFullSsa.slot entry dst], none⟩) := by
    simp [CoreToFullSsa.instr] <;> rfl
  have fetched := site.appended_fetch projected unique fits stopAt within dispatch nextAt appended
    (by rw [BeamcProofs.Ssa.instr_edge_eq]; rfl) lowered
  have tProcess := process_of_reds process
  have targetEval : Prim.eval runtime t.currentModule t.process .send [pidV, msgV] =
      .failed exception { beamProcess with reds := t.process.reds } left := by
    rw [tProcess]
    simp only [Prim.eval, evalIndependent] at evaluated ⊢
    split at evaluated
    · cases evaluated
    · cases evaluated
      rfl
  refine .raising (exception := exception) (left := left) (right := left) (beamProcess := beamProcess)
    (ssaProcess := { beamProcess with reds := t.process.reds }) clear site.handlers.2.1 ?_ ?_ rfl ?_
  · rw [LiftGuard.source_fetch_reference runtime source s sourceAt]
    simp [FullBeam.exec, FullBeam.Src.read, vpid, vmsg, evaluated]
  · rw [LiftSsaExt.step_of_fetch runtime program t fetched]
    simp [LiftSsaExt.exec, FullSsa.exec, FullSsa.execPrim, targetRead, targetEval]
  · rfl

end BeamcProofs.Sim.BeamToSsa.LiftRecv
