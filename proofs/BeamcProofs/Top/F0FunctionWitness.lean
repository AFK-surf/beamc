import BeamcProofs.Top.LiftHopF0
import BeamcProofs.Sim.BeamToSsa.LiftFuncRows

/-! # `F0Function` on the real lift (E1, C3 12-13)

`LiftF0Rows.lift_function_f0` (and `_rows`, `_terms`) take `F0Function m info` for
the function they lift. On a real lift every function row of the prepared plan meets it, given
the allowlist (`F0Only`) and the two facts the narrow certified build checks fail-closed:
function ranges (`CompileSpec.functionRanges`) and at most `u32::MAX` modules
(`CompileSpec.modulesFit`). -/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open BeamcProofs.Sim.BeamToSsa

namespace LiftHopGeneric

/-- **`F0Function` of every function of the real lift.** -/
theorem f0Function_of_real {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core)
    (allowed : F0Only real)
    (ranges : ∀ m ∈ real.beam.modules.val, LiftFuncRows.FunctionRanges m)
    (few : real.beam.modules.val.length ≤ 2 ^ 32 - 1) :
    ∀ (fid : Nat) info m, real.plan.ctx.funcs.val[fid]? = some info →
      real.beam.modules.val[info.module.val]? = some m → LiftF0Rows.F0Function m info :=
  LiftFuncRows.f0Function_of_ranges real.prepares
    (fun m mem ins inside => .inl (allowed m mem ins inside))
    (fun m mem ins inside => LiftF0Rows.noTry_of_admitted (allowed m mem ins inside))
    ranges few

end LiftHopGeneric

end BeamcProofs.Top
