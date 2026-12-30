import BeamcProofs.Sim.BeamToSsa.LiftLinkedSites

/-! A caught exception resumes at its handler: the source passes the
handler's label (`landingLabel`), then `try_case` reads the exception while
the target follows its landing path to the linked reader (`tryLanding`).
The site is the source frame before the unwind (`caughtFrame`): the lifter's
handler stack still has the handler's row at `try_case`.
The successor site after `try_case` comes from the production dispatch. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftTryLandings

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted
open LiftMixed

variable {World : Type}

/-- The cursor after the production `try_case` dispatch, as a placement:
the same row with the exception reader appended, one target instruction
further. -/
theorem try_case_successor {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s : Frame} {landing : Frame}
    {handler : Handler} (site : FramePlacement core (caughtFrame s handler) landing)
    {after : FnLift} {ins : beam.BeamInstr} {a : beam.BeamArg} {y : U32}
    {exc : Exception} {stop : Usize} {regs : RegFile}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 106#u16)
    (operand : ins.args.val[0]? = some a) (isY : a = .YReg y ∨ ∃ ty, a = .TypedReg y true ty)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok 0#usize, after))
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.point.pc + 1))
    (instructions : ∀ row, after.blocks.val[site.current.val]? = some row →
      row.instrs.val <+: site.original.instrs.val)
    (registers : LiftFrame.RegistersAgree after site.entry.params.val
      (((s.regs.write 0 (.atom (Beam.classAtom exc.cls))).write 1 exc.reason).write 2
        (.rawStacktrace exc.cls exc.stacktrace)) regs) :
    FrameSite core
      { s with point := { s.point with pc := s.point.pc + 1 }, caught := none, regs :=
        (((s.regs.write 0 (.atom (Beam.classAtom exc.cls))).write 1 exc.reason).write 2
          (.rawStacktrace exc.cls exc.stacktrace)) }
      { landing with point := { landing.point with pc := landing.point.pc + 1 }, regs } := by
  obtain ⟨next, _, _, _, _, prefixRow, _, _, _, advance, emission, _, finalRow, instrs, _, _, afterLay,
    _, afterWidth, _, _, handlerRelation, afterCur, _⟩ :=
    production_try_case_successor site bytecode opcode operand isY dispatch stopAt within rfl
  refine ⟨{
    fn := site.fn
    lifted := site.lifted
    context := site.context
    block := site.block
    bytecode := next
    state := after
    base := site.base
    offset := site.offset + 1
    current := site.current
    dense := site.dense
    original := site.original
    prefixRow := prefixRow
    row := site.row
    entry := site.entry
    visited := site.visited
    sameModule := site.sameModule
    sourcePc := by rw [advance]; exact nextPc
    emission := emission
    active := afterCur
    prefixAt := finalRow
    originalAt := site.originalAt
    reachable := site.reachable
    visitedWidth := site.visitedWidth
    visitedRows := site.visitedRows
    rank := site.rank
    sourceMod := site.sourceMod
    functionMod := site.functionMod
    linked := site.linked
    rowAt := site.rowAt
    entryAt := site.entryAt
    instructionPrefix := instructions prefixRow finalRow
    widthLower := site.widthLower
    widthUpper := site.widthUpper
    offsetEq := by
      rw [instrs, List.length_append, List.length_singleton, site.offsetEq]
      omega
    targetPc := by
      show ({ landing.point with pc := landing.point.pc + 1 } : Point) = _
      rw [site.targetPc]
      rfl
    registers := registers
    registerWidth := by
      obtain ⟨sized, bounded⟩ := site.registerWidth
      refine ⟨?_, ?_⟩
      · rw [afterWidth, afterLay]
        exact sized
      · rw [afterWidth]
        exact bounded
    handlers := handlerRelation
    contextOrigin := site.contextOrigin }⟩

/-- At `try_case`, the source reads the caught exception while the target
follows its landing path to the linked reader; both resume at the cursor
after the production dispatch. -/
theorem try_landing {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : State World} {landing : Frame}
    {handler : Handler} (site : FramePlacement core (caughtFrame s.frame handler) { landing with caught := none })
    {after : FnLift} {ins : beam.BeamInstr} {a : beam.BeamArg} {y : U32}
    {targetHandler : Handler} {exc : Exception}
    {stop : Usize} {slot : Nat} {writes : List Nat} {regs : RegFile}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 106#u16)
    (operand : ins.args.val[0]? = some a) (isY : a = .YReg y ∨ ∃ ty, a = .TypedReg y true ty)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok 0#usize, after))
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (path : LandingPrefix program t.frame landing)
    (sourceCaught : s.frame.caught = some (handler, exc)) (targetCaught : t.frame.caught = some (targetHandler, exc))
    (kind : handler.kind = targetHandler.kind) (slotEq : handler.slot = slot) (tryKind : handler.kind = .tryHandler)
    (sourceAt : source.fetch s.frame.point = some (.reference (.tryCase slot)))
    (reader : program.fetch landing.point = some (.landing .tryHandler writes))
    (bound : FullSsa.bindResults landing.regs writes (LiftSsaExt.landingValues runtime .tryHandler exc) = some regs)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (instructions : ∀ row, after.blocks.val[site.current.val]? = some row →
      row.instrs.val <+: site.original.instrs.val)
    (registers : LiftFrame.RegistersAgree after site.entry.params.val
      (((s.frame.regs.write 0 (.atom (Beam.classAtom exc.cls))).write 1 exc.reason).write 2
        (.rawStacktrace exc.cls exc.stacktrace)) regs) :
    ContinuingSite runtime source program core s t :=
  .tryLanding path sourceCaught targetCaught kind slotEq tryKind sourceAt reader bound
    (try_case_successor site bytecode opcode operand isY dispatch stopAt within nextPc instructions registers)

end BeamcProofs.Sim.BeamToSsa.LiftTryLandings
