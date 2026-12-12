import BeamcProofs.Sim.BeamToSsa.LiftFrameAdvance

/-!
**A row view of a live placement (`RowSite`).** Operand reads (`Top.LiftReadPrefix`) only look at
the active row of a placement: the function and its linkage, the compiler state and the row it is
emitting into, the register relation, and the fetch of a data instruction appended to that row.
They never use where the placement stands in the emission schedule (`emission`, `sourcePc`).
`FramePlacement.toRowSite` is the view of a bytecode start; a placement inside a multi-piece
lowering (a `bs_match` piece) has the same view.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted

/-- The active row of a live placement, as operand reads see it. -/
structure RowSite (core : ssa.SsaProgram) (source target : Frame) where
  fn : ssa.SsaFunction
  lifted : LinkedLift core fn
  context : Frontend.Context
  bytecode : Usize
  state : FnLift
  base : Nat
  current : U32
  original : ssa.SsaBlock
  prefixRow : ssa.SsaBlock
  entry : ssa.SsaBlock
  active : state.cur = some current
  prefixAt : state.blocks.val[current.val]? = some prefixRow
  linked : (CoreToFullSsa.programLink core).callee fn.id = some (fn, base)
  registers : LiftFrame.RegistersAgree state entry.params.val source.regs target.regs
  /-- A data instruction emitted into the row `i` rows past its prefix is fetched `i` rows past
  the target point. -/
  fetchData : ∀ {program : LiftSsaExt.Program} {external : Exports},
    LiftSsaExt.program core external = some program →
    CoreToFullSsa.ModuleFunctionAt core fn base →
    lifted.emitted.blocks.val.length < ssa.verify.NONE.val →
    ∀ {instruction : ssa.SsaInstr} {i : Nat},
      original.instrs.val[prefixRow.instrs.val.length + i]? = some instruction →
      ssa.verify.instr_edge instruction = ok none →
      ∃ body, program.lowerInstr (.ofProgram core) fn base entry.params.val instruction
        (CoreToFullSsa.programLink core) = some body ∧
        program.fetch { target.point with pc := target.point.pc + i } = some body

/-- The row view of a bytecode start. -/
def FramePlacement.toRowSite {core : ssa.SsaProgram} {s t : Frame} (site : FramePlacement core s t) :
    RowSite core s t where
  fn := site.fn
  lifted := site.lifted
  context := site.context
  bytecode := site.bytecode
  state := site.state
  base := site.base
  current := site.current
  original := site.original
  prefixRow := site.prefixRow
  entry := site.entry
  active := site.active
  prefixAt := site.prefixAt
  linked := site.linked
  registers := site.registers
  fetchData := by
    intro _ _ projected located fits _ _ emitted noEdge
    exact site.fetch_data_instruction projected located fits emitted noEdge

end BeamcProofs.Sim.BeamToSsa.LiftMixed
