import BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites

/-! Exceptions/try lift side, handler stack operations at a frame placement (Front C):
`try` (104) / `catch` (62) push a handler (`LocalStepSite.handlerEnter`), `try_end` (105) /
`catch_end` (63) pop it (`LocalStepSite.handlerEnd`). Neither emits a linked SSA instruction: the
lifter applies the static handler-stack effect and the target stays put. -/

namespace BeamcProofs.Top.LiftExHandlers

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed

variable {World : Type}

/-- **`try` / `catch` at a frame placement.** The source pushes the handler of its Y slot and fail
label; the lifter pushes the matching static row. -/
theorem handler_enter_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {isCatch : Bool} {ins : beam.BeamInstr} {slot handlerPc : Nat} {slotArg labelArg : beam.BeamArg}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = if isCatch then 62#u16 else 104#u16)
    (args : ins.args.val = [slotArg, labelArg]) (slotOk : HandlerSlot slotArg slot)
    (labelPc : ∀ label, BeamcCore.Lift.ssa.lift.label_of labelArg = ok label →
      site.context.pc label.val = some handlerPc)
    (fetched : source.fetch s.frame.point = some (.reference (handlerEnterInstruction isCatch slot handlerPc)))
    (uncaught : s.frame.caught = none)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  exact ⟨none, .placed site (.handlerEnter found opcode dispatch fetched uncaught stopAt within nextPc args slotOk
    labelPc)⟩

/-- **`try_end` / `catch_end` at a frame placement.** The source pops its active handler; the
lifter pops the matching static row. -/
theorem handler_end_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {isCatch : Bool} {ins : beam.BeamInstr} {slot : Nat}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = if isCatch then 63#u16 else 105#u16)
    (fetched : source.fetch s.frame.point = some (.reference (handlerEndInstruction isCatch slot)))
    (uncaught : s.frame.caught = none)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  exact ⟨none, .placed site (.handlerEnd found opcode dispatch fetched uncaught stopAt within nextPc)⟩

/-- The source decoding of a handler entry's slot: a Y register's slot. -/
theorem handler_slot_of_register {y : U32} (small : y.val < 1024) :
    HandlerSlot (.YReg y) (1024 + y.val) :=
  ⟨y, .inl rfl, small, rfl⟩

/-- The source decoding of a handler entry's label: the jump target is the label's PC. -/
theorem handler_label_pc {ctx : Frontend.Context} {labelArg : beam.BeamArg} {pc : Nat}
    (jumped : ctx.jumpTarget labelArg = some pc) :
    ∀ label, BeamcCore.Lift.ssa.lift.label_of labelArg = ok label → ctx.pc label.val = some pc := by
  intro label named
  cases labelArg with
  | Label v =>
    simp only [BeamcCore.Lift.ssa.lift.label_of] at named
    obtain rfl := (Result.ok_injective named).symm
    simp only [Frontend.Context.jumpTarget] at jumped
    split at jumped
    · cases jumped
    · exact jumped
  | _ => simp [Frontend.Context.jumpTarget] at jumped

end BeamcProofs.Top.LiftExHandlers
