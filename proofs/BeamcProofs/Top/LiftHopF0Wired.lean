import BeamcProofs.Top.LiftHopF0Closed
import BeamcProofs.Top.Narrow

/-! **`liftHop_f0_wired` (LV, for V5's top assembly).** `liftHop_f0_closed` with the inputs the
narrow certified build gives taken from its run, so that only the runtime's BIF table remains.

| `liftHop_f0_closed` input | here |
|---|---|
| `narrow` | `CompileSpec certifiedMode`'s `narrow` field (`check_narrow` in the certified build), at `real.beam = st.beam` |
| `exactTable` | named: `R-RT-BIFTABLE`, the runtime's builtins are exactly the BIF-first table (the headline's `LoadsImage.bifTable`) |
| `directExported` | named until E1's `program_tables` check lands (`direct_imports_exported`, integration branch `integ/cross-module-direct`) |
| `directTails` | named until F-B's ★1 proves `DirectTailsLinked` (`REFERENCE-F0`) |
| `atoms` | `atoms`: the headline's `InternedAtomsAgree` (`Stmt.liftHop`'s `RuntimeAtomsAgree`) |

`compiled` and `beam` are what the run gives once V5's chain (`CertifiedRun`, `Stmt.realLift`)
and this branch share a base: `compiled` is `CertifiedRun`'s `CompileSpec certifiedMode`, and
`beam` is `Stmt.realLift`'s choice of `real`, whose `beam` is the run's `st.beam`. -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa

/-- **The narrow lift hop, wired to the certified run.** -/
theorem liftHop_f0_wired
    {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} (compiled : CompileSpec certifiedMode raw target witness extra st)
    {World : Type} (runtime : Runtime World) (real : RealLift st.core)
    (beam : real.beam = st.beam)
    (atoms : RuntimeAtomsAgree real.link.names runtime)
    (exactTable : LiftVisibleExports.BifFirstExactN real.link real.link.names)
    (directExported : DirectImportsExported real) (directTails : DirectTailsLinked st.core) :
    ∃ input, Opt.Extracted.CoreToFullSsa.programExt st.core (linkExternal real.link) = some input ∧
      ∃ lifted, LiftSsaExt.program st.core (linkExternal real.link) = some lifted ∧
        LiftVertical.project lifted = input ∧
        ∀ call (process : Process World) start,
          SourceBoot real.canonical call process start →
          call.args.all (CallRep.accepts .term) = true →
          ∃ s, call.entry input = some s ∧
            SafeHop (FullSsa.step runtime input) (LiftGuard.sourceStep runtime real.canonical)
              (State.initial s process call.args) start := by
  have narrow : BeamcCore.Lift.ssa.program.check_narrow real.beam st.core true = ok (.Ok ()) := by
    have h := compiled.narrow
    rw [certified_certifiedMode] at h
    rw [beam]; exact h
  exact liftHop_f0_closed runtime real narrow exactTable directExported directTails atoms

end BeamcProofs.Top.LiftHopGeneric
