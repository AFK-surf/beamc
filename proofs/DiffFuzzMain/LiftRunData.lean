/-
`lake env lean --run DiffFuzzMain/LiftRunData.lean`: run one module (`LIFT_BEAM`, default `rt.beam`) through the
extracted decoder and lifter outside the kernel (the interpreter; no `native_decide`) and print every stage as Lean
source, for the data file of `Top/Rt`. The lines before `BEGIN` say whether the translations and the reference
projection the witness needs are defined on it.
-/
import BeamcProofs.DiffFuzz.LiftStages

open Lean Meta Aeneas Aeneas.Std
open BeamcProofs.DiffFuzz.LeanSource
open BeamcProofs.DiffFuzz.F0Stages (ok? readRaw vec)
open BeamcProofs.DiffFuzz.LiftStages
open BeamcProofs.Sim.BeamToSsa

def define {T : Type} [ToJson T] (label : String) (ty : Name) (value : T) : MetaM Unit := do
  let src ← BeamcProofs.DiffFuzz.LeanSource.print ty value
  IO.println s!"def {label} : {ref ty} :=\n  {src}\n"

def need {α : Type} : Except String α → MetaM α
  | .ok a => pure a
  | .error e => throwError "STAGE-ERROR {e}"

def run : MetaM Unit := do
  let path := (← IO.getEnv "LIFT_BEAM").getD "../tests/fixtures/rt/rt.beam"
  let raw ← readRaw path
  let decoded ← need (ok? "decode_module" (beamc_core.beam.decode_module raw))
  let (_, m) ← need (plain "take_reflection_chunks" (BeamcCore.Reflect.beam.take_reflection_chunks decoded))
  let beam : BeamcCore.Lift.beam.BeamProgram := { modules := vec [m] }
  let plan ← need (ok? "lift_prepare" (BeamcCore.Lift.ssa.program.lift_prepare beam))
  let core ← need (ok? "lift_program_mode" (BeamcCore.Lift.ssa.program.lift_program_mode beam
    BeamcCore.Lift.build_mode.CERTIFIED_BUILD))
  let link : BeamcProofs.Frontend.Linkage := { names := core.atom_table.val, builtin := fun _ _ _ => false }
  let funs := some (BeamcProofs.Top.LiftFunIndex.funIndexOf plan)
  let standard := BeamcProofs.Opt.Extracted.CoreToFullSsa.program core (fun _ _ _ => .undefined) funs
  let extended := BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt core (fun _ _ _ => .undefined) funs
  let linked := LiftSsaExt.program core (fun _ _ _ => .undefined) funs
  let projected := LiftSourceNames.projectModules link plan (fun _ => [])
  IO.println s!"DEFINED CoreToFullSsa.program {standard.isSome}"
  IO.println s!"DEFINED LiftSsaExt.program {linked.isSome}"
  IO.println s!"DEFINED programExt {extended.isSome}"
  IO.println s!"DEFINED projectModules {projected.isSome}"
  IO.println "BEGIN"
  define "raw" ``RawTy raw
  define "decoded" ``beamc_core.beam.BeamModule decoded
  define "beamModule" ``beamc_core.beam.BeamModule m
  define "plan" ``BeamcCore.Lift.ssa.program.LiftPlan plan
  define "core" ``BeamcCore.Opt.ssa.SsaProgram core
  let mut i := 0
  for info in plan.ctx.funcs.val do
    let some mc := plan.ctx.mods.val[info.module.val]? | throwError "STAGE-ERROR no context"
    let input : BeamcCore.Lift.ssa.lift.LiftInput :=
      ⟨plan.ctx.atoms.names.deref, plan.ctx.extra, m, mc, plan.literals.deref⟩
    for (label, s) in ← need (states input info) do
      define s!"f{i}.{label}" ``BeamcCore.Lift.ssa.lift.FnLift s
    i := i + 1
  IO.println "END"

/-- No `#eval`, as `audit.sh` asks of runners. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `BeamcProofs.DiffFuzz.LiftStages }] {}
  let _ ← run.run' {} |>.toIO { fileName := "LiftRunData", fileMap := default } { env }
