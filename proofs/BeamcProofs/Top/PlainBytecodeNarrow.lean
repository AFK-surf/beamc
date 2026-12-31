import BeamcProofs.Top.LiftCleanEntry
import BeamcProofs.Top.NarrowLiterals

/-! # `PlainBytecode` of an accepted program (`FLOAT-BYTECODE`)

`check_narrow` counts the modules and bounds each module's code. Neither looks at an opcode, so they
stay as they are when the certified build admits more
instructions. Today it still refuses the F3, F4 and F5 opcodes, so no accepted program has one yet.
-/

namespace BeamcProofs.Top.LiftCleanEntry

open Aeneas Aeneas.Std Result

/-- **A program the certified build accepts meets `PlainBytecode`.** -/
theorem plain_of_narrow {prog : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    (narrow : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) : PlainBytecode prog where
  modulesFit := (Narrow.check_narrow_ok narrow).2.2.1
  codeFits := fun m member => ((Narrow.check_narrow_ok narrow).1 m member).2

end BeamcProofs.Top.LiftCleanEntry
