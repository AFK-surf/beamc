import BeamcProofs.Sim.BeamToSsa.LiftMixed
import BeamcProofs.Opt.Extracted.ProgramSimulation

/-! # `APPLY-CALLEE-AGREE` at the agreeing pairs of a program (`ApplyCallees`)

The one named input for where a dynamic `m:f` call goes (V5's link contract, `ApplyCalleeF0`),
shared by the external call the lifter lowers to `apply` (`callExt`, PR-C #1626) and the BEAM
`apply` / `apply_last` instructions (112 / 113, PR-D). At a reachable agreeing pair whose target is
about to run `callApply` on the atoms `m` / `f` and the same argument values:

* `ext`: a source `callExt m f args mode` steps alike (`ApplyCalleeAgree`: the target alone emits
  `evApply`);
* `op`: a source `apply (.reg a) (.reg b) args mode` whose registers hold the atoms steps alike
  (`ApplyOpCalleeAgree`: the source `apply` emits `evApply` too, `FullMachine.lean` `apply`).

A non-atom module or function (`badarg`) is outside the premise on both sides.

**Depends on `APPLY-ERLANG-STUB`** (SPEC_MISMATCH, #1649; D review of #1684): with a program's own
`erlang` module, `m:f = erlang:apply/2,3` enters the stub in the source semantics (a
`call_ext_only erlang:apply/3` loop) while the native `callApply` is expanded by beamrt, so neither
agreement holds there. `ApplyCalleeF0` either waits for that row to close (the source call /
`apply` of `erlang:apply` taking `evApply` itself) or excludes `(m, f) = (erlang, apply)` by a
premise `check_narrow` guarantees. -/

namespace BeamcProofs.Top.LiftF0Sites

open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open Spec FullMachine

variable {World : Type}

/-- **`APPLY-CALLEE-AGREE` at the agreeing pairs reachable from `entry`** (named input, owner V5,
discharged by `ApplyCalleeF0`). -/
structure ApplyCallees (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram)
    [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] (lifted : LiftSsaExt.Program)
    (folded : LiftGuard.SourceProgram) (entry : State World) : Prop where
  ext : ∀ (s t ready : State World) (m f : Nat) (args : List FullBeam.Src) (mode : CallMode)
      (values : List FullVal) (modOp funOp : FullSsa.Operand) (operands : List FullSsa.Operand)
      (targetMode : CallMode),
    BeamcProofs.Opt.Extracted.ProgramSimulation.Reachable (LiftGuard.sourceStep runtime folded) entry s →
    StatesAgree core lifted s t → LiftBranchTrace.Prefix runtime lifted t ready [] →
    folded.fetch s.frame.point = some (.reference (.callExt m f args mode)) →
    args.mapM (FullBeam.Src.read s.frame.regs) = some values →
    lifted.fetch ready.frame.point = some (.reference (.control (.callApply modOp funOp operands targetMode))) →
    operands.mapM (FullSsa.Operand.read ready.frame.regs) = some values →
    modOp.read ready.frame.regs = some (.atom m) → funOp.read ready.frame.regs = some (.atom f) →
    ApplyCalleeAgree core runtime folded lifted s ready m f values
  op : ∀ (s t ready : State World) (m f a b : Nat) (args : List FullBeam.Src) (mode : CallMode)
      (values : List FullVal) (modOp funOp : FullSsa.Operand) (operands : List FullSsa.Operand)
      (targetMode : CallMode),
    BeamcProofs.Opt.Extracted.ProgramSimulation.Reachable (LiftGuard.sourceStep runtime folded) entry s →
    StatesAgree core lifted s t → LiftBranchTrace.Prefix runtime lifted t ready [] →
    folded.fetch s.frame.point = some (.reference (.apply (.reg a) (.reg b) args mode)) →
    s.frame.regs a = some (.atom m) → s.frame.regs b = some (.atom f) →
    args.mapM (FullBeam.Src.read s.frame.regs) = some values →
    lifted.fetch ready.frame.point = some (.reference (.control (.callApply modOp funOp operands targetMode))) →
    operands.mapM (FullSsa.Operand.read ready.frame.regs) = some values →
    modOp.read ready.frame.regs = some (.atom m) → funOp.read ready.frame.regs = some (.atom f) →
    ApplyOpCalleeAgree core runtime folded lifted s ready m f values

end BeamcProofs.Top.LiftF0Sites
