import BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites
import BeamcProofs.Sim.BeamToSsa.LiftFuncInfoDispatch

/-!
`FuncInfoNoHandler`: the lifter refuses a `func_info` (opcode 2) reached with a non-empty
handler stack (`ssa/lift.rs`, the `OP_FUNC_INFO` arm of `lift_instr`, fail-closed). So at a
placed `func_info` inside its block, the live lifter state has no handler.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

/-- **`FuncInfoNoHandler`** (G4-try `TryOpen.funcInfoNoHandler`): at a placed `func_info`
row inside its block (`index < bend`), the lifter state has no handler. -/
theorem FramePlacement.func_info_no_handler {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Spec.FullMachine.Frame}
    (site : FramePlacement core s t) {ins : beamc_core.beam.BeamInstr} {stop : Usize}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 2#u16) :
    site.state.hstack.val = [] := by
  obtain ⟨skip, after, run⟩ :=
    site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  exact LiftFuncInfo.func_info_dispatch_empty bytecode opcode run

end BeamcProofs.Sim.BeamToSsa.LiftMixed
