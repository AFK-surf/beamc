import BeamcProofs.Top.Pipeline
import BeamcProofs.Opt.Extracted.CoreToFullSsa

/-! # The run's FunT index table (definitions only)

`LiftFunIndex.funIndexOf` and `Stages.funIndex`, kept below `Top/Obligations.lean` so the
composition layer can state its fields under the run's table (`some st.funIndex`). Their facts stay
in `Top/LiftFunIndex.lean` and `Top/FunIndexTop.lean`. -/

namespace BeamcProofs.Top.LiftFunIndex

open Aeneas Aeneas.Std Result
open BeamcCore.Lift

/-- **The FunT row of a lifted function**, by module atom and `FuncId`: its FunT index and the
FunT's own `num_free` (the same decoded `FunEntry`, so a closure's capture count is the FunT's). -/
def funIndexOf (plan : ssa.program.LiftPlan) (modAtom id : Nat) : Option (Nat × Nat) := do
  let (m, mc) ← (plan.prog.modules.val.zip plan.ctx.mods.val).find? fun p => p.2.mod_atom.val = modAtom
  let fe ← m.funs.val.find? fun fe => (mc.label_func.val[fe.label.val]?).map (·.val) = some id
  return (fe.index.val, fe.num_free.val)

end BeamcProofs.Top.LiftFunIndex

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open BeamcProofs.Opt.Extracted

/-- **The run's FunT index table**: `LiftFunIndex.funIndexOf` of the plan the lifter prepares from the
run's beam program (by module atom and `FuncId`: the FunT index and `num_free` of the lambda). Every
certified run prepares (`CompileSpec.lifted`); a program the lifter does not prepare has the empty
table. -/
def Stages.funIndex (st : Stages) : CoreToFullSsa.FunIndexTable :=
  fun m id =>
    match (BeamcCore.Lift.ssa.program.lift_prepare st.beam).match with
    | .ok (.Ok plan) => LiftFunIndex.funIndexOf plan m id
    | _ => none

end BeamcProofs.Top
