import BeamcProofs.Opt.FullPassSound.All12.ClosedDriverAndArithWitness
import BeamcProofs.Opt.Extracted.PipelineDriver
import BeamcProofs.Opt.Extracted.PipelineDriverLinks

namespace BeamcProofs.Opt.FullPassSound.RealOptimizeProgram

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Frontend Spec FullMachine
open Sim (EventABI EventReductionRun EventState redsNat
  a64LTS a64RedsBackend x86LTS x86RedsBackend)
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open Sim.EndToEnd (TraceSelection SelectedTrace)
open Opt.Extracted
open BeamcProofs.Opt.FullPassSound.EmittedIsaExamples
open BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass
open BeamcProofs.Opt.FullPassSound.ProductionDriverStages

/-! ## Section 1: Closed `All12` Stage & Pipeline Constructors for Real `opt.optimize_program`

Wraps the real Aeneas-extracted top-level optimizer drivers
`BeamcCore.Opt.opt.optimize_program` and `BeamcCore.Opt.opt.optimize_program_with_stats`
(proved in `BeamcProofs.Opt.Extracted.PipelineDriver` and `PipelineDriverLinks`)
into closed `All12` `ProductionOptStage` and `ProductionPipeline` combinators that
automatically discharge `StageBoundary`, `PreemptionCertificate`, and
`InfiniteTraceRefinesAt`. -/

/-- Closed `ProductionOptStage` constructor for the real parameter-free top-level
`opt.optimize_program_with_stats` (with production `opt.wf.check_program` and
`opt.facts.check`), parameterized by `Pipeline.DriverStageRefinements`. -/
theorem ProductionOptStage.ofRealOptimizeProgramWithStats {contract : ProgramPassContract}
    {p q : ssa.SsaProgram}
    {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (ran : opt.optimize_program_with_stats p plan = ok (core.result.Result.Ok (q, stats)))
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (sourceLowered : CoreToFullSsa.program p external = some (program p))
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (hAtoms : q.atom_table = p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink q).funs =
      funSignatures (CoreToFullSsa.programLink p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program q)).isSome = (call.entry (program p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t →
        call.entry (program p) = some s →
        (∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          Pipeline.DriverStageRefinements runtime program initial) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args))) :
    ProductionOptStage contract (program p) (program q) :=
  .ofRefines
    (StageBoundary.ofCorePrograms sourceLowered targetLowered hAtoms hSigs hExports)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hSrc, hTgt, hStages⟩ :=
        (links runtime valid linked call process validCall ht hs).1
      have href := Pipeline.optimize_program_with_stats_refines runtime program initial
        hStages ran
      simpa [Pipeline.Between, hSrc, hTgt] using href)
    (.ofCoreLowering targetLowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, _, entry, stepProgress⟩ :=
        (links runtime valid linked call process validCall ht hs).2
      exact infinite_refines_of_paired_stutter entry stepProgress))

/-- Closed `ProductionOptStage` constructor for `opt.optimize_program_with_stats`
directly from pass-level `Pipeline.PassRefinements`. -/
theorem ProductionOptStage.ofRealOptimizeProgramWithStatsOfPasses {contract : ProgramPassContract}
    {p q : ssa.SsaProgram}
    {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (ran : opt.optimize_program_with_stats p plan = ok (core.result.Result.Ok (q, stats)))
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (sourceLowered : CoreToFullSsa.program p external = some (program p))
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (hAtoms : q.atom_table = p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink q).funs =
      funSignatures (CoreToFullSsa.programLink p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program q)).isSome = (call.entry (program p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t →
        call.entry (program p) = some s →
        (∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          Pipeline.PassRefinements runtime program initial) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args))) :
    ProductionOptStage contract (program p) (program q) :=
  ProductionOptStage.ofRealOptimizeProgramWithStats ran program
    sourceLowered targetLowered hAtoms hSigs hExports
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨⟨initial, hSrc, hTgt, hPasses⟩, hProg⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨⟨initial, hSrc, hTgt, hPasses.driver⟩, hProg⟩)

/-- Closed `ProductionOptStage` constructor for the real parameter-free top-level
`opt.optimize_program`, parameterized by `Pipeline.DriverStageRefinements`. -/
theorem ProductionOptStage.ofRealOptimizeProgram {contract : ProgramPassContract}
    {p q : ssa.SsaProgram}
    {plan : witness.ProgramWitness}
    (ran : opt.optimize_program p plan = ok (core.result.Result.Ok q))
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (sourceLowered : CoreToFullSsa.program p external = some (program p))
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (hAtoms : q.atom_table = p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink q).funs =
      funSignatures (CoreToFullSsa.programLink p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program q)).isSome = (call.entry (program p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t →
        call.entry (program p) = some s →
        (∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          Pipeline.DriverStageRefinements runtime program initial) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args))) :
    ProductionOptStage contract (program p) (program q) :=
  .ofRefines
    (StageBoundary.ofCorePrograms sourceLowered targetLowered hAtoms hSigs hExports)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hSrc, hTgt, hStages⟩ :=
        (links runtime valid linked call process validCall ht hs).1
      have href := Pipeline.optimize_program_refines runtime program initial
        hStages ran
      simpa [Pipeline.Between, hSrc, hTgt] using href)
    (.ofCoreLowering targetLowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, _, entry, stepProgress⟩ :=
        (links runtime valid linked call process validCall ht hs).2
      exact infinite_refines_of_paired_stutter entry stepProgress))

/-- Closed `ProductionOptStage` constructor for the real parameter-free top-level
`opt.optimize_program` directly from pass-level `Pipeline.PassRefinements`
(`Pipeline.optimize_program_refines_of_passes`). -/
theorem ProductionOptStage.ofRealOptimizeProgramOfPasses {contract : ProgramPassContract}
    {p q : ssa.SsaProgram}
    {plan : witness.ProgramWitness}
    (ran : opt.optimize_program p plan = ok (core.result.Result.Ok q))
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (sourceLowered : CoreToFullSsa.program p external = some (program p))
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (hAtoms : q.atom_table = p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink q).funs =
      funSignatures (CoreToFullSsa.programLink p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program q)).isSome = (call.entry (program p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t →
        call.entry (program p) = some s →
        (∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          Pipeline.PassRefinements runtime program initial) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args))) :
    ProductionOptStage contract (program p) (program q) :=
  .ofRefines
    (StageBoundary.ofCorePrograms sourceLowered targetLowered hAtoms hSigs hExports)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hSrc, hTgt, hPasses⟩ :=
        (links runtime valid linked call process validCall ht hs).1
      have href := Pipeline.optimize_program_refines_of_passes runtime hPasses ran
      simpa [Pipeline.Between, hSrc, hTgt] using href)
    (.ofCoreLowering targetLowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, _, entry, stepProgress⟩ :=
        (links runtime valid linked call process validCall ht hs).2
      exact infinite_refines_of_paired_stutter entry stepProgress))

/-- Zero-obligation `ProductionOptStage` constructor for the fallback path of
`opt.optimize_program` (e.g., checkpoint or `opt_verify_final` rejection), where
the driver returns the original program unchanged (`q = p`). -/
theorem ProductionOptStage.ofRealOptimizeProgramFallback (contract : ProgramPassContract)
    {p q : ssa.SsaProgram}
    {plan : witness.ProgramWitness}
    (_ran : opt.optimize_program p plan = ok (core.result.Result.Ok q))
    (hFallback : q = p)
    {external : Exports} {source target : FullSsa.Program}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program q external = some target) :
    ProductionOptStage contract source target := by
  have same : source = target := by
    rw [hFallback, before] at after
    exact Option.some.inj after
  exact .ofIdentity contract same

/-- Zero-obligation `ProductionOptStage` constructor for the fallback path of
`opt.optimize_program_with_stats`, where the driver returns the original program
unchanged (`q = p`). -/
theorem ProductionOptStage.ofRealOptimizeProgramWithStatsFallback (contract : ProgramPassContract)
    {p q : ssa.SsaProgram}
    {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (_ran : opt.optimize_program_with_stats p plan = ok (core.result.Result.Ok (q, stats)))
    (hFallback : q = p)
    {external : Exports} {source target : FullSsa.Program}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program q external = some target) :
    ProductionOptStage contract source target := by
  have same : source = target := by
    rw [hFallback, before] at after
    exact Option.some.inj after
  exact .ofIdentity contract same

/-- Wrap a real `opt.optimize_program_with_stats` stage into a `ProductionPipeline`. -/
theorem ProductionPipeline.ofRealOptimizeProgramWithStats {contract : ProgramPassContract}
    {p q : ssa.SsaProgram}
    {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (ran : opt.optimize_program_with_stats p plan = ok (core.result.Result.Ok (q, stats)))
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (sourceLowered : CoreToFullSsa.program p external = some (program p))
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (hAtoms : q.atom_table = p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink q).funs =
      funSignatures (CoreToFullSsa.programLink p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program q)).isSome = (call.entry (program p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t →
        call.entry (program p) = some s →
        (∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          Pipeline.PassRefinements runtime program initial) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args))) :
    ProductionPipeline contract (program p) (program q) :=
  .cons
    (ProductionOptStage.ofRealOptimizeProgramWithStatsOfPasses ran program
      sourceLowered targetLowered hAtoms hSigs hExports links)
    (.nil _)

/-- Wrap a real `opt.optimize_program` stage into a `ProductionPipeline`. -/
theorem ProductionPipeline.ofRealOptimizeProgram {contract : ProgramPassContract}
    {p q : ssa.SsaProgram}
    {plan : witness.ProgramWitness}
    (ran : opt.optimize_program p plan = ok (core.result.Result.Ok q))
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (sourceLowered : CoreToFullSsa.program p external = some (program p))
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (hAtoms : q.atom_table = p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink q).funs =
      funSignatures (CoreToFullSsa.programLink p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program q)).isSome = (call.entry (program p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t →
        call.entry (program p) = some s →
        (∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          Pipeline.PassRefinements runtime program initial) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args))) :
    ProductionPipeline contract (program p) (program q) :=
  .cons
    (ProductionOptStage.ofRealOptimizeProgramOfPasses ran program
      sourceLowered targetLowered hAtoms hSigs hExports links)
    (.nil _)

/-- Wrap a fallback `opt.optimize_program` result (`q = p`) into a `ProductionPipeline`. -/
theorem ProductionPipeline.ofRealOptimizeProgramFallback (contract : ProgramPassContract)
    {p q : ssa.SsaProgram}
    {plan : witness.ProgramWitness}
    (ran : opt.optimize_program p plan = ok (core.result.Result.Ok q))
    (hFallback : q = p)
    {external : Exports} {source target : FullSsa.Program}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program q external = some target) :
    ProductionPipeline contract source target :=
  .cons (ProductionOptStage.ofRealOptimizeProgramFallback contract ran hFallback before after)
    (.nil _)

/-- When `opt.wf.check_program` rejects the input, `opt.optimize_program` returns
that error verbatim and an unoptimized error-passthrough preserves `ProductionPipeline`. -/
theorem ProductionPipeline.ofRealOptimizeProgramInputRejection (contract : ProgramPassContract)
    (p : ssa.SsaProgram) (plan : witness.ProgramWitness)
    {err : BeamcCore.Opt.CompileError}
    (rejected : opt.wf.check_program p = ok (core.result.Result.Err err))
    (source : FullSsa.Program) :
    opt.optimize_program p plan = ok (core.result.Result.Err err) ∧
    ProductionPipeline contract source source :=
  ⟨Pipeline.optimize_program_input_rejection p plan rejected, .nil _⟩

/-- Input validator rejection propagates verbatim through `opt.optimize_program_with_stats`. -/
theorem optimize_program_with_stats_input_rejection
    (p : ssa.SsaProgram) (plan : witness.ProgramWitness) {err : BeamcCore.Opt.CompileError}
    (rejected : opt.wf.check_program p = ok (core.result.Result.Err err)) :
    opt.optimize_program_with_stats p plan = ok (core.result.Result.Err err) := by
  simp [opt.optimize_program_with_stats, opt.opt_begin, rejected,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok]

/-- Successful `opt.optimize_program_with_stats` implies `opt.optimize_program`
returns the same optimized program `q`. -/
theorem optimize_program_with_stats_ok_implies_optimize_program_ok
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (ran : opt.optimize_program_with_stats p plan = ok (core.result.Result.Ok (q, stats))) :
    opt.optimize_program p plan = ok (core.result.Result.Ok q) := by
  simp [opt.optimize_program, ran, bind_ok]

/-- Rejected `opt.optimize_program_with_stats` implies `opt.optimize_program`
returns the same `CompileError`. -/
theorem optimize_program_with_stats_err_implies_optimize_program_err
    {p : ssa.SsaProgram} {plan : witness.ProgramWitness} {err : BeamcCore.Opt.CompileError}
    (ran : opt.optimize_program_with_stats p plan = ok (core.result.Result.Err err)) :
    opt.optimize_program p plan = ok (core.result.Result.Err err) := by
  simp [opt.optimize_program, ran, bind_ok]

/-- If `opt.opt_result` is reached with `run.fell_back = true` on a non-empty run,
the returned program is guaranteed equal to `orig`. -/
theorem opt_result_fell_back_eq_orig {run : opt.OptRun} {orig out : ssa.SsaProgram}
    {valid : Bool} {stats : opt.OptStats}
    (hne : run.empty = false) (hfb : run.fell_back = true)
    (ran : opt.opt_result run orig valid = ok (out, stats)) :
    out = orig ∧ stats.fell_back = true := by
  unfold opt.opt_result at ran
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hfb, Pipeline.clone_program, bind_ok] at ran
  cases ok_injective ran
  exact ⟨rfl, rfl⟩

/-- If `opt.opt_result` is reached with `valid = false` on a non-empty run,
the returned program is guaranteed equal to `orig` with `stats.fell_back = true`. -/
theorem opt_result_invalid_eq_orig {run : opt.OptRun} {orig out : ssa.SsaProgram}
    {stats : opt.OptStats}
    (hne : run.empty = false)
    (ran : opt.opt_result run orig false = ok (out, stats)) :
    out = orig ∧ stats.fell_back = true := by
  unfold opt.opt_result at ran
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at ran
  by_cases hfb : run.fell_back = true
  · simp only [hfb, Pipeline.clone_program, bind_ok] at ran
    cases ok_injective ran
    exact ⟨rfl, rfl⟩
  · simp only [hfb, Pipeline.clone_program, bind_ok] at ran
    cases ok_injective ran
    exact ⟨rfl, rfl⟩

/-! ## Section 2: End-to-End Dual-ISA Charging Master Theorems for Real `opt.optimize_program` -/

/-- End-to-end AArch64 master theorem wiring raw `.beam` bytes → `beam.decode_module`
→ real top-level `opt.optimize_program` (`Pipeline.PassRefinements` + `OptimizerChecks`)
→ real `encode.aarch64.emit_ops` → finite/infinite trace refinement + active `x27`
preemption bound. -/
theorem beam_bytes_after_real_optimize_program_to_a64_charging {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    (ran : opt.optimize_program p plan = ok (core.result.Result.Ok q))
    (program : ssa.SsaProgram → FullSsa.Program) {external : Exports}
    (sourceLowered : CoreToFullSsa.program p external = some (program p))
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (hAtoms : q.atom_table = p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink q).funs =
      funSignatures (CoreToFullSsa.programLink p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program q)).isSome = (call.entry (program p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t →
        call.entry (program p) = some s →
        (∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          Pipeline.PassRefinements runtime program initial) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args)))
    {source finalTarget : FullSsa.Program}
    (prePipeline : ProductionPipeline contract source (program p))
    (postPipeline : ProductionPipeline contract (program q) finalTarget)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : contract runtime)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    (e0 : encode.aarch64.A64Emitter) (ops : Slice mach.MachOp)
    (labels : U32) (safepoints : Usize) (pb : U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → Sim.FragA64 op)
    (hl : Sim.LocalLabels ops.val labels.val)
    (hbuf : e0.buf.val.length + 20 * ops.val.length < U32.max)
    (hsize : 20 * ops.val.length < 1048576)
    (abi : EventABI Sim.A64St World) (costs : Nat → Option Nat)
    (layout : Sim.SsaToMach.FullTrace.Placement)
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes finalTarget).RuntimeLinked runtime)
    (validCall : call.ValidFor (optimizePrograms passes finalTarget))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes finalTarget) = some targetEntry)
    (machSel : ChargingMachOpSelection ops.val runtime
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes finalTarget) layout))
    (m0 : Sim.MState)
    (hm0Pc : m0.pc = 0) (hm0Ov : m0.mulOverflow = none)
    (hm0Rep : machSel.represents (State.initial targetEntry process call.args) (m0, process.world))
    (matchGroup : ∀ addr pending m₀ m₁ m₂ cpu tr w₁ w₂,
      pending 0 = none → pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m₀ cpu → Sim.A64FusedMatch addr pending m₁ cpu →
      machSel.group (m₁, w₁) tr (m₂, w₂) →
      ∀ src, machSel.represents src (m₀, w₁) → machSel.represents src (m₁, w₁))
    (matchStop : ∀ addr pending m₀ m₁ cpu tr final w,
      pending 0 = none → pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m₀ cpu → Sim.A64FusedMatch addr pending m₁ cpu →
      machSel.stops (m₁, w) tr final →
      ∀ src, machSel.represents src (m₀, w) → machSel.represents src (m₁, w))
    (abiReturn : ∀ addr pending m cpu w v,
      pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m cpu →
      machSel.stops (m, w) [.evReturn v] (.returned v) → abi.returnAt cpu v)
    (abiExit : ∀ addr pending m cpu w e,
      pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m cpu →
      machSel.stops (m, w) [.evExit e] (.exited e) → abi.exitAt cpu e) :
    ∃ out e addr pending origBeam sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi runtime (a64RedsBackend e.buf.val) costs
          (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes finalTarget) layout))
        (native : EventState Sim.A64St World),
      encode.aarch64.emit_ops e0 ops labels safepoints pb = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending ops.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS ops.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram link bytes origBeam ∧
      call.entry (compile origBeam) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime origBeam) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes finalTarget)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine costs) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) costs n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) :=
  beam_bytes_after_production_pipeline_to_a64_charging
    (prePipeline.append
      ((ProductionPipeline.ofRealOptimizeProgram ran program
        sourceLowered targetLowered hAtoms hSigs hExports links).append postPipeline))
    passes link bytes runtime validRuntime beamModule decoded supported decodedSource
    e0 ops labels safepoints pb hf hl hbuf hsize abi costs layout call process
    linked validCall entry machSel m0 hm0Pc hm0Ov hm0Rep matchGroup matchStop abiReturn abiExit

/-- End-to-end x86-64 master theorem wiring raw `.beam` bytes → `beam.decode_module`
→ real top-level `opt.optimize_program` (`Pipeline.PassRefinements` + `OptimizerChecks`)
→ real `encode.x86_64.emit_ops` → finite/infinite trace refinement + active `r14`
preemption bound. -/
theorem beam_bytes_after_real_optimize_program_to_x86_charging {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    (ran : opt.optimize_program p plan = ok (core.result.Result.Ok q))
    (program : ssa.SsaProgram → FullSsa.Program) {external : Exports}
    (sourceLowered : CoreToFullSsa.program p external = some (program p))
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (hAtoms : q.atom_table = p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink q).funs =
      funSignatures (CoreToFullSsa.programLink p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program q)).isSome = (call.entry (program p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t →
        call.entry (program p) = some s →
        (∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          Pipeline.PassRefinements runtime program initial) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args)))
    {source finalTarget : FullSsa.Program}
    (prePipeline : ProductionPipeline contract source (program p))
    (postPipeline : ProductionPipeline contract (program q) finalTarget)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : contract runtime)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    (e0 : encode.x86_64.X86Emitter) (ops : Slice mach.MachOp)
    (labels : U32) (safepoints : Usize) (pb : U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → Sim.FragX86 op)
    (hl : Sim.LocalLabels ops.val labels.val)
    (hbuf : e0.buf.val.length + 10 * ops.val.length < U32.max)
    (hsize : 10 * ops.val.length < 2147483648)
    (abi : EventABI Sim.X86St World) (costs : Nat → Option Nat)
    (layout : Sim.SsaToMach.FullTrace.Placement)
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes finalTarget).RuntimeLinked runtime)
    (validCall : call.ValidFor (optimizePrograms passes finalTarget))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes finalTarget) = some targetEntry)
    (machSel : ChargingMachOpSelection ops.val runtime
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes finalTarget) layout))
    (m0 : Sim.MState)
    (hm0Ov : m0.mulOverflow = none)
    (hm0Rep : machSel.represents (State.initial targetEntry process call.args) (m0, process.world))
    (matchGroup : ∀ addr m₀ m₁ m₂ cpu tr w₁ w₂,
      Sim.X86Match addr m₀ cpu → Sim.X86Match addr m₁ cpu →
      machSel.group (m₁, w₁) tr (m₂, w₂) →
      ∀ src, machSel.represents src (m₀, w₁) → machSel.represents src (m₁, w₁))
    (matchStop : ∀ addr m₀ m₁ cpu tr final w,
      Sim.X86Match addr m₀ cpu → Sim.X86Match addr m₁ cpu →
      machSel.stops (m₁, w) tr final →
      ∀ src, machSel.represents src (m₀, w) → machSel.represents src (m₁, w))
    (abiReturn : ∀ addr m cpu w v,
      Sim.X86Match addr m cpu →
      machSel.stops (m, w) [.evReturn v] (.returned v) → abi.returnAt cpu v)
    (abiExit : ∀ addr m cpu w e,
      Sim.X86Match addr m cpu →
      machSel.stops (m, w) [.evExit e] (.exited e) → abi.exitAt cpu e) :
    ∃ out e addr origBeam sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi runtime (x86RedsBackend e.buf.val) costs
          (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes finalTarget) layout))
        (native : EventState Sim.X86St World),
      encode.x86_64.emit_ops e0 ops labels safepoints pb = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS ops.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram link bytes origBeam ∧
      call.entry (compile origBeam) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime origBeam) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes finalTarget)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine costs) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) costs n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) :=
  beam_bytes_after_production_pipeline_to_x86_charging
    (prePipeline.append
      ((ProductionPipeline.ofRealOptimizeProgram ran program
        sourceLowered targetLowered hAtoms hSigs hExports links).append postPipeline))
    passes link bytes runtime validRuntime beamModule decoded supported decodedSource
    e0 ops labels safepoints pb hf hl hbuf hsize abi costs layout call process
    linked validCall entry machSel m0 hm0Ov hm0Rep matchGroup matchStop abiReturn abiExit

/-- End-to-end AArch64 master theorem for `opt.optimize_program_with_stats`. -/
theorem beam_bytes_after_real_optimize_program_with_stats_to_a64_charging
    {contract : ProgramPassContract}
    {p q : ssa.SsaProgram}
    {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (ran : opt.optimize_program_with_stats p plan = ok (core.result.Result.Ok (q, stats)))
    (program : ssa.SsaProgram → FullSsa.Program) {external : Exports}
    (sourceLowered : CoreToFullSsa.program p external = some (program p))
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (hAtoms : q.atom_table = p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink q).funs =
      funSignatures (CoreToFullSsa.programLink p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program q)).isSome = (call.entry (program p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t →
        call.entry (program p) = some s →
        (∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          Pipeline.PassRefinements runtime program initial) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args)))
    {source finalTarget : FullSsa.Program}
    (prePipeline : ProductionPipeline contract source (program p))
    (postPipeline : ProductionPipeline contract (program q) finalTarget)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : contract runtime)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    (e0 : encode.aarch64.A64Emitter) (ops : Slice mach.MachOp)
    (labels : U32) (safepoints : Usize) (pb : U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → Sim.FragA64 op)
    (hl : Sim.LocalLabels ops.val labels.val)
    (hbuf : e0.buf.val.length + 20 * ops.val.length < U32.max)
    (hsize : 20 * ops.val.length < 1048576)
    (abi : EventABI Sim.A64St World) (costs : Nat → Option Nat)
    (layout : Sim.SsaToMach.FullTrace.Placement)
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes finalTarget).RuntimeLinked runtime)
    (validCall : call.ValidFor (optimizePrograms passes finalTarget))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes finalTarget) = some targetEntry)
    (machSel : ChargingMachOpSelection ops.val runtime
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes finalTarget) layout))
    (m0 : Sim.MState)
    (hm0Pc : m0.pc = 0) (hm0Ov : m0.mulOverflow = none)
    (hm0Rep : machSel.represents (State.initial targetEntry process call.args) (m0, process.world))
    (matchGroup : ∀ addr pending m₀ m₁ m₂ cpu tr w₁ w₂,
      pending 0 = none → pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m₀ cpu → Sim.A64FusedMatch addr pending m₁ cpu →
      machSel.group (m₁, w₁) tr (m₂, w₂) →
      ∀ src, machSel.represents src (m₀, w₁) → machSel.represents src (m₁, w₁))
    (matchStop : ∀ addr pending m₀ m₁ cpu tr final w,
      pending 0 = none → pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m₀ cpu → Sim.A64FusedMatch addr pending m₁ cpu →
      machSel.stops (m₁, w) tr final →
      ∀ src, machSel.represents src (m₀, w) → machSel.represents src (m₁, w))
    (abiReturn : ∀ addr pending m cpu w v,
      pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m cpu →
      machSel.stops (m, w) [.evReturn v] (.returned v) → abi.returnAt cpu v)
    (abiExit : ∀ addr pending m cpu w e,
      pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m cpu →
      machSel.stops (m, w) [.evExit e] (.exited e) → abi.exitAt cpu e) :
    ∃ out e addr pending origBeam sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi runtime (a64RedsBackend e.buf.val) costs
          (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes finalTarget) layout))
        (native : EventState Sim.A64St World),
      encode.aarch64.emit_ops e0 ops labels safepoints pb = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending ops.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS ops.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram link bytes origBeam ∧
      call.entry (compile origBeam) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime origBeam) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes finalTarget)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine costs) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) costs n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) :=
  beam_bytes_after_real_optimize_program_to_a64_charging
    (optimize_program_with_stats_ok_implies_optimize_program_ok ran)
    program sourceLowered targetLowered hAtoms hSigs hExports links
    prePipeline postPipeline passes link bytes runtime validRuntime beamModule decoded
    supported decodedSource e0 ops labels safepoints pb hf hl hbuf hsize abi costs layout
    call process linked validCall entry machSel m0 hm0Pc hm0Ov hm0Rep matchGroup matchStop
    abiReturn abiExit

/-- End-to-end x86-64 master theorem for `opt.optimize_program_with_stats`. -/
theorem beam_bytes_after_real_optimize_program_with_stats_to_x86_charging
    {contract : ProgramPassContract}
    {p q : ssa.SsaProgram}
    {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (ran : opt.optimize_program_with_stats p plan = ok (core.result.Result.Ok (q, stats)))
    (program : ssa.SsaProgram → FullSsa.Program) {external : Exports}
    (sourceLowered : CoreToFullSsa.program p external = some (program p))
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (hAtoms : q.atom_table = p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink q).funs =
      funSignatures (CoreToFullSsa.programLink p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program q)).isSome = (call.entry (program p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t →
        call.entry (program p) = some s →
        (∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          Pipeline.PassRefinements runtime program initial) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args)))
    {source finalTarget : FullSsa.Program}
    (prePipeline : ProductionPipeline contract source (program p))
    (postPipeline : ProductionPipeline contract (program q) finalTarget)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : contract runtime)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    (e0 : encode.x86_64.X86Emitter) (ops : Slice mach.MachOp)
    (labels : U32) (safepoints : Usize) (pb : U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → Sim.FragX86 op)
    (hl : Sim.LocalLabels ops.val labels.val)
    (hbuf : e0.buf.val.length + 10 * ops.val.length < U32.max)
    (hsize : 10 * ops.val.length < 2147483648)
    (abi : EventABI Sim.X86St World) (costs : Nat → Option Nat)
    (layout : Sim.SsaToMach.FullTrace.Placement)
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes finalTarget).RuntimeLinked runtime)
    (validCall : call.ValidFor (optimizePrograms passes finalTarget))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes finalTarget) = some targetEntry)
    (machSel : ChargingMachOpSelection ops.val runtime
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes finalTarget) layout))
    (m0 : Sim.MState)
    (hm0Ov : m0.mulOverflow = none)
    (hm0Rep : machSel.represents (State.initial targetEntry process call.args) (m0, process.world))
    (matchGroup : ∀ addr m₀ m₁ m₂ cpu tr w₁ w₂,
      Sim.X86Match addr m₀ cpu → Sim.X86Match addr m₁ cpu →
      machSel.group (m₁, w₁) tr (m₂, w₂) →
      ∀ src, machSel.represents src (m₀, w₁) → machSel.represents src (m₁, w₁))
    (matchStop : ∀ addr m₀ m₁ cpu tr final w,
      Sim.X86Match addr m₀ cpu → Sim.X86Match addr m₁ cpu →
      machSel.stops (m₁, w) tr final →
      ∀ src, machSel.represents src (m₀, w) → machSel.represents src (m₁, w))
    (abiReturn : ∀ addr m cpu w v,
      Sim.X86Match addr m cpu →
      machSel.stops (m, w) [.evReturn v] (.returned v) → abi.returnAt cpu v)
    (abiExit : ∀ addr m cpu w e,
      Sim.X86Match addr m cpu →
      machSel.stops (m, w) [.evExit e] (.exited e) → abi.exitAt cpu e) :
    ∃ out e addr origBeam sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi runtime (x86RedsBackend e.buf.val) costs
          (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes finalTarget) layout))
        (native : EventState Sim.X86St World),
      encode.x86_64.emit_ops e0 ops labels safepoints pb = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS ops.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram link bytes origBeam ∧
      call.entry (compile origBeam) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime origBeam) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes finalTarget)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine costs) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) costs n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) :=
  beam_bytes_after_real_optimize_program_to_x86_charging
    (optimize_program_with_stats_ok_implies_optimize_program_ok ran)
    program sourceLowered targetLowered hAtoms hSigs hExports links
    prePipeline postPipeline passes link bytes runtime validRuntime beamModule decoded
    supported decodedSource e0 ops labels safepoints pb hf hl hbuf hsize abi costs layout
    call process linked validCall entry machSel m0 hm0Ov hm0Rep matchGroup matchStop
    abiReturn abiExit

/-- End-to-end AArch64 master theorem for `opt.optimize_program` using
`Pipeline.DriverStageRefinements` directly. -/
theorem beam_bytes_after_real_optimize_program_driver_to_a64_charging
    {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    (ran : opt.optimize_program p plan = ok (core.result.Result.Ok q))
    (program : ssa.SsaProgram → FullSsa.Program) {external : Exports}
    (sourceLowered : CoreToFullSsa.program p external = some (program p))
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (hAtoms : q.atom_table = p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink q).funs =
      funSignatures (CoreToFullSsa.programLink p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program q)).isSome = (call.entry (program p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t →
        call.entry (program p) = some s →
        (∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          Pipeline.DriverStageRefinements runtime program initial) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args)))
    {source finalTarget : FullSsa.Program}
    (prePipeline : ProductionPipeline contract source (program p))
    (postPipeline : ProductionPipeline contract (program q) finalTarget)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : contract runtime)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    (e0 : encode.aarch64.A64Emitter) (ops : Slice mach.MachOp)
    (labels : U32) (safepoints : Usize) (pb : U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → Sim.FragA64 op)
    (hl : Sim.LocalLabels ops.val labels.val)
    (hbuf : e0.buf.val.length + 20 * ops.val.length < U32.max)
    (hsize : 20 * ops.val.length < 1048576)
    (abi : EventABI Sim.A64St World) (costs : Nat → Option Nat)
    (layout : Sim.SsaToMach.FullTrace.Placement)
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes finalTarget).RuntimeLinked runtime)
    (validCall : call.ValidFor (optimizePrograms passes finalTarget))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes finalTarget) = some targetEntry)
    (machSel : ChargingMachOpSelection ops.val runtime
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes finalTarget) layout))
    (m0 : Sim.MState)
    (hm0Pc : m0.pc = 0) (hm0Ov : m0.mulOverflow = none)
    (hm0Rep : machSel.represents (State.initial targetEntry process call.args) (m0, process.world))
    (matchGroup : ∀ addr pending m₀ m₁ m₂ cpu tr w₁ w₂,
      pending 0 = none → pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m₀ cpu → Sim.A64FusedMatch addr pending m₁ cpu →
      machSel.group (m₁, w₁) tr (m₂, w₂) →
      ∀ src, machSel.represents src (m₀, w₁) → machSel.represents src (m₁, w₁))
    (matchStop : ∀ addr pending m₀ m₁ cpu tr final w,
      pending 0 = none → pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m₀ cpu → Sim.A64FusedMatch addr pending m₁ cpu →
      machSel.stops (m₁, w) tr final →
      ∀ src, machSel.represents src (m₀, w) → machSel.represents src (m₁, w))
    (abiReturn : ∀ addr pending m cpu w v,
      pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m cpu →
      machSel.stops (m, w) [.evReturn v] (.returned v) → abi.returnAt cpu v)
    (abiExit : ∀ addr pending m cpu w e,
      pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m cpu →
      machSel.stops (m, w) [.evExit e] (.exited e) → abi.exitAt cpu e) :
    ∃ out e addr pending origBeam sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi runtime (a64RedsBackend e.buf.val) costs
          (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes finalTarget) layout))
        (native : EventState Sim.A64St World),
      encode.aarch64.emit_ops e0 ops labels safepoints pb = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending ops.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS ops.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram link bytes origBeam ∧
      call.entry (compile origBeam) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime origBeam) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes finalTarget)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine costs) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) costs n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) :=
  beam_bytes_after_production_pipeline_to_a64_charging
    (prePipeline.append
      (.cons (ProductionOptStage.ofRealOptimizeProgram ran program
        sourceLowered targetLowered hAtoms hSigs hExports links) postPipeline))
    passes link bytes runtime validRuntime beamModule decoded supported decodedSource
    e0 ops labels safepoints pb hf hl hbuf hsize abi costs layout call process
    linked validCall entry machSel m0 hm0Pc hm0Ov hm0Rep matchGroup matchStop abiReturn abiExit

/-- End-to-end x86-64 master theorem for `opt.optimize_program` using
`Pipeline.DriverStageRefinements` directly. -/
theorem beam_bytes_after_real_optimize_program_driver_to_x86_charging
    {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    (ran : opt.optimize_program p plan = ok (core.result.Result.Ok q))
    (program : ssa.SsaProgram → FullSsa.Program) {external : Exports}
    (sourceLowered : CoreToFullSsa.program p external = some (program p))
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (hAtoms : q.atom_table = p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink q).funs =
      funSignatures (CoreToFullSsa.programLink p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program q)).isSome = (call.entry (program p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t →
        call.entry (program p) = some s →
        (∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          Pipeline.DriverStageRefinements runtime program initial) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args)))
    {source finalTarget : FullSsa.Program}
    (prePipeline : ProductionPipeline contract source (program p))
    (postPipeline : ProductionPipeline contract (program q) finalTarget)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : contract runtime)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    (e0 : encode.x86_64.X86Emitter) (ops : Slice mach.MachOp)
    (labels : U32) (safepoints : Usize) (pb : U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → Sim.FragX86 op)
    (hl : Sim.LocalLabels ops.val labels.val)
    (hbuf : e0.buf.val.length + 10 * ops.val.length < U32.max)
    (hsize : 10 * ops.val.length < 2147483648)
    (abi : EventABI Sim.X86St World) (costs : Nat → Option Nat)
    (layout : Sim.SsaToMach.FullTrace.Placement)
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes finalTarget).RuntimeLinked runtime)
    (validCall : call.ValidFor (optimizePrograms passes finalTarget))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes finalTarget) = some targetEntry)
    (machSel : ChargingMachOpSelection ops.val runtime
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes finalTarget) layout))
    (m0 : Sim.MState)
    (hm0Ov : m0.mulOverflow = none)
    (hm0Rep : machSel.represents (State.initial targetEntry process call.args) (m0, process.world))
    (matchGroup : ∀ addr m₀ m₁ m₂ cpu tr w₁ w₂,
      Sim.X86Match addr m₀ cpu → Sim.X86Match addr m₁ cpu →
      machSel.group (m₁, w₁) tr (m₂, w₂) →
      ∀ src, machSel.represents src (m₀, w₁) → machSel.represents src (m₁, w₁))
    (matchStop : ∀ addr m₀ m₁ cpu tr final w,
      Sim.X86Match addr m₀ cpu → Sim.X86Match addr m₁ cpu →
      machSel.stops (m₁, w) tr final →
      ∀ src, machSel.represents src (m₀, w) → machSel.represents src (m₁, w))
    (abiReturn : ∀ addr m cpu w v,
      Sim.X86Match addr m cpu →
      machSel.stops (m, w) [.evReturn v] (.returned v) → abi.returnAt cpu v)
    (abiExit : ∀ addr m cpu w e,
      Sim.X86Match addr m cpu →
      machSel.stops (m, w) [.evExit e] (.exited e) → abi.exitAt cpu e) :
    ∃ out e addr origBeam sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi runtime (x86RedsBackend e.buf.val) costs
          (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes finalTarget) layout))
        (native : EventState Sim.X86St World),
      encode.x86_64.emit_ops e0 ops labels safepoints pb = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS ops.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram link bytes origBeam ∧
      call.entry (compile origBeam) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime origBeam) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes finalTarget)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine costs) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) costs n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) :=
  beam_bytes_after_production_pipeline_to_x86_charging
    (prePipeline.append
      (.cons (ProductionOptStage.ofRealOptimizeProgram ran program
        sourceLowered targetLowered hAtoms hSigs hExports links) postPipeline))
    passes link bytes runtime validRuntime beamModule decoded supported decodedSource
    e0 ops labels safepoints pb hf hl hbuf hsize abi costs layout call process
    linked validCall entry machSel m0 hm0Ov hm0Rep matchGroup matchStop abiReturn abiExit

/-- Zero-obligation end-to-end AArch64 master theorem for the fallback path of
`opt.optimize_program` (`q = p`). -/
theorem beam_bytes_after_real_optimize_program_fallback_to_a64_charging
    {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    (ran : opt.optimize_program p plan = ok (core.result.Result.Ok q))
    (hFallback : q = p)
    {external : Exports} {source origSsa outSsa finalTarget : FullSsa.Program}
    (before : CoreToFullSsa.program p external = some origSsa)
    (after : CoreToFullSsa.program q external = some outSsa)
    (prePipeline : ProductionPipeline contract source origSsa)
    (postPipeline : ProductionPipeline contract outSsa finalTarget)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : contract runtime)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    (e0 : encode.aarch64.A64Emitter) (ops : Slice mach.MachOp)
    (labels : U32) (safepoints : Usize) (pb : U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → Sim.FragA64 op)
    (hl : Sim.LocalLabels ops.val labels.val)
    (hbuf : e0.buf.val.length + 20 * ops.val.length < U32.max)
    (hsize : 20 * ops.val.length < 1048576)
    (abi : EventABI Sim.A64St World) (costs : Nat → Option Nat)
    (layout : Sim.SsaToMach.FullTrace.Placement)
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes finalTarget).RuntimeLinked runtime)
    (validCall : call.ValidFor (optimizePrograms passes finalTarget))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes finalTarget) = some targetEntry)
    (machSel : ChargingMachOpSelection ops.val runtime
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes finalTarget) layout))
    (m0 : Sim.MState)
    (hm0Pc : m0.pc = 0) (hm0Ov : m0.mulOverflow = none)
    (hm0Rep : machSel.represents (State.initial targetEntry process call.args) (m0, process.world))
    (matchGroup : ∀ addr pending m₀ m₁ m₂ cpu tr w₁ w₂,
      pending 0 = none → pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m₀ cpu → Sim.A64FusedMatch addr pending m₁ cpu →
      machSel.group (m₁, w₁) tr (m₂, w₂) →
      ∀ src, machSel.represents src (m₀, w₁) → machSel.represents src (m₁, w₁))
    (matchStop : ∀ addr pending m₀ m₁ cpu tr final w,
      pending 0 = none → pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m₀ cpu → Sim.A64FusedMatch addr pending m₁ cpu →
      machSel.stops (m₁, w) tr final →
      ∀ src, machSel.represents src (m₀, w) → machSel.represents src (m₁, w))
    (abiReturn : ∀ addr pending m cpu w v,
      pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m cpu →
      machSel.stops (m, w) [.evReturn v] (.returned v) → abi.returnAt cpu v)
    (abiExit : ∀ addr pending m cpu w e,
      pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m cpu →
      machSel.stops (m, w) [.evExit e] (.exited e) → abi.exitAt cpu e) :
    ∃ out e addr pending origBeam sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi runtime (a64RedsBackend e.buf.val) costs
          (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes finalTarget) layout))
        (native : EventState Sim.A64St World),
      encode.aarch64.emit_ops e0 ops labels safepoints pb = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending ops.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS ops.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram link bytes origBeam ∧
      call.entry (compile origBeam) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime origBeam) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes finalTarget)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine costs) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) costs n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) :=
  beam_bytes_after_production_pipeline_to_a64_charging
    (prePipeline.append
      ((ProductionPipeline.ofRealOptimizeProgramFallback contract ran hFallback before after).append
        postPipeline))
    passes link bytes runtime validRuntime beamModule decoded supported decodedSource
    e0 ops labels safepoints pb hf hl hbuf hsize abi costs layout call process
    linked validCall entry machSel m0 hm0Pc hm0Ov hm0Rep matchGroup matchStop abiReturn abiExit

/-- Zero-obligation end-to-end x86-64 master theorem for the fallback path of
`opt.optimize_program` (`q = p`). -/
theorem beam_bytes_after_real_optimize_program_fallback_to_x86_charging
    {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    (ran : opt.optimize_program p plan = ok (core.result.Result.Ok q))
    (hFallback : q = p)
    {external : Exports} {source origSsa outSsa finalTarget : FullSsa.Program}
    (before : CoreToFullSsa.program p external = some origSsa)
    (after : CoreToFullSsa.program q external = some outSsa)
    (prePipeline : ProductionPipeline contract source origSsa)
    (postPipeline : ProductionPipeline contract outSsa finalTarget)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : contract runtime)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    (e0 : encode.x86_64.X86Emitter) (ops : Slice mach.MachOp)
    (labels : U32) (safepoints : Usize) (pb : U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → Sim.FragX86 op)
    (hl : Sim.LocalLabels ops.val labels.val)
    (hbuf : e0.buf.val.length + 10 * ops.val.length < U32.max)
    (hsize : 10 * ops.val.length < 2147483648)
    (abi : EventABI Sim.X86St World) (costs : Nat → Option Nat)
    (layout : Sim.SsaToMach.FullTrace.Placement)
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes finalTarget).RuntimeLinked runtime)
    (validCall : call.ValidFor (optimizePrograms passes finalTarget))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes finalTarget) = some targetEntry)
    (machSel : ChargingMachOpSelection ops.val runtime
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes finalTarget) layout))
    (m0 : Sim.MState)
    (hm0Ov : m0.mulOverflow = none)
    (hm0Rep : machSel.represents (State.initial targetEntry process call.args) (m0, process.world))
    (matchGroup : ∀ addr m₀ m₁ m₂ cpu tr w₁ w₂,
      Sim.X86Match addr m₀ cpu → Sim.X86Match addr m₁ cpu →
      machSel.group (m₁, w₁) tr (m₂, w₂) →
      ∀ src, machSel.represents src (m₀, w₁) → machSel.represents src (m₁, w₁))
    (matchStop : ∀ addr m₀ m₁ cpu tr final w,
      Sim.X86Match addr m₀ cpu → Sim.X86Match addr m₁ cpu →
      machSel.stops (m₁, w) tr final →
      ∀ src, machSel.represents src (m₀, w) → machSel.represents src (m₁, w))
    (abiReturn : ∀ addr m cpu w v,
      Sim.X86Match addr m cpu →
      machSel.stops (m, w) [.evReturn v] (.returned v) → abi.returnAt cpu v)
    (abiExit : ∀ addr m cpu w e,
      Sim.X86Match addr m cpu →
      machSel.stops (m, w) [.evExit e] (.exited e) → abi.exitAt cpu e) :
    ∃ out e addr origBeam sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi runtime (x86RedsBackend e.buf.val) costs
          (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes finalTarget) layout))
        (native : EventState Sim.X86St World),
      encode.x86_64.emit_ops e0 ops labels safepoints pb = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS ops.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram link bytes origBeam ∧
      call.entry (compile origBeam) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime origBeam) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes finalTarget)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine costs) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) costs n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) :=
  beam_bytes_after_production_pipeline_to_x86_charging
    (prePipeline.append
      ((ProductionPipeline.ofRealOptimizeProgramFallback contract ran hFallback before after).append
        postPipeline))
    passes link bytes runtime validRuntime beamModule decoded supported decodedSource
    e0 ops labels safepoints pb hf hl hbuf hsize abi costs layout call process
    linked validCall entry machSel m0 hm0Ov hm0Rep matchGroup matchStop abiReturn abiExit

/-- End-to-end AArch64 master theorem for the input-rejection error-passthrough
path of `opt.optimize_program`: proves `opt.optimize_program p plan = ok (.Err err)`
and that compiling the unoptimized fallback program preserves traces and `x27` bounds. -/
theorem beam_bytes_after_real_optimize_program_error_passthrough_to_a64_charging
    {contract : ProgramPassContract}
    (p : ssa.SsaProgram) (plan : witness.ProgramWitness)
    {err : BeamcCore.Opt.CompileError}
    (rejected : opt.wf.check_program p = ok (core.result.Result.Err err))
    {source finalTarget : FullSsa.Program}
    (fallbackPipeline : ProductionPipeline contract source finalTarget)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : contract runtime)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    (e0 : encode.aarch64.A64Emitter) (ops : Slice mach.MachOp)
    (labels : U32) (safepoints : Usize) (pb : U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → Sim.FragA64 op)
    (hl : Sim.LocalLabels ops.val labels.val)
    (hbuf : e0.buf.val.length + 20 * ops.val.length < U32.max)
    (hsize : 20 * ops.val.length < 1048576)
    (abi : EventABI Sim.A64St World) (costs : Nat → Option Nat)
    (layout : Sim.SsaToMach.FullTrace.Placement)
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes finalTarget).RuntimeLinked runtime)
    (validCall : call.ValidFor (optimizePrograms passes finalTarget))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes finalTarget) = some targetEntry)
    (machSel : ChargingMachOpSelection ops.val runtime
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes finalTarget) layout))
    (m0 : Sim.MState)
    (hm0Pc : m0.pc = 0) (hm0Ov : m0.mulOverflow = none)
    (hm0Rep : machSel.represents (State.initial targetEntry process call.args) (m0, process.world))
    (matchGroup : ∀ addr pending m₀ m₁ m₂ cpu tr w₁ w₂,
      pending 0 = none → pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m₀ cpu → Sim.A64FusedMatch addr pending m₁ cpu →
      machSel.group (m₁, w₁) tr (m₂, w₂) →
      ∀ src, machSel.represents src (m₀, w₁) → machSel.represents src (m₁, w₁))
    (matchStop : ∀ addr pending m₀ m₁ cpu tr final w,
      pending 0 = none → pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m₀ cpu → Sim.A64FusedMatch addr pending m₁ cpu →
      machSel.stops (m₁, w) tr final →
      ∀ src, machSel.represents src (m₀, w) → machSel.represents src (m₁, w))
    (abiReturn : ∀ addr pending m cpu w v,
      pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m cpu →
      machSel.stops (m, w) [.evReturn v] (.returned v) → abi.returnAt cpu v)
    (abiExit : ∀ addr pending m cpu w e,
      pending ops.val.length = none →
      Sim.A64FusedMatch addr pending m cpu →
      machSel.stops (m, w) [.evExit e] (.exited e) → abi.exitAt cpu e) :
    opt.optimize_program p plan = ok (core.result.Result.Err err) ∧
    ∃ out e addr pending origBeam sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi runtime (a64RedsBackend e.buf.val) costs
          (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes finalTarget) layout))
        (native : EventState Sim.A64St World),
      encode.aarch64.emit_ops e0 ops labels safepoints pb = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending ops.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS ops.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram link bytes origBeam ∧
      call.entry (compile origBeam) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime origBeam) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes finalTarget)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine costs) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) costs n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) :=
  ⟨(ProductionPipeline.ofRealOptimizeProgramInputRejection contract p plan rejected source).1,
   beam_bytes_after_production_pipeline_to_a64_charging
     fallbackPipeline passes link bytes runtime validRuntime beamModule decoded supported
     decodedSource e0 ops labels safepoints pb hf hl hbuf hsize abi costs layout call process
     linked validCall entry machSel m0 hm0Pc hm0Ov hm0Rep matchGroup matchStop abiReturn abiExit⟩

/-- End-to-end x86-64 master theorem for the input-rejection error-passthrough
path of `opt.optimize_program`. -/
theorem beam_bytes_after_real_optimize_program_error_passthrough_to_x86_charging
    {contract : ProgramPassContract}
    (p : ssa.SsaProgram) (plan : witness.ProgramWitness)
    {err : BeamcCore.Opt.CompileError}
    (rejected : opt.wf.check_program p = ok (core.result.Result.Err err))
    {source finalTarget : FullSsa.Program}
    (fallbackPipeline : ProductionPipeline contract source finalTarget)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : contract runtime)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    (e0 : encode.x86_64.X86Emitter) (ops : Slice mach.MachOp)
    (labels : U32) (safepoints : Usize) (pb : U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → Sim.FragX86 op)
    (hl : Sim.LocalLabels ops.val labels.val)
    (hbuf : e0.buf.val.length + 10 * ops.val.length < U32.max)
    (hsize : 10 * ops.val.length < 2147483648)
    (abi : EventABI Sim.X86St World) (costs : Nat → Option Nat)
    (layout : Sim.SsaToMach.FullTrace.Placement)
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes finalTarget).RuntimeLinked runtime)
    (validCall : call.ValidFor (optimizePrograms passes finalTarget))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes finalTarget) = some targetEntry)
    (machSel : ChargingMachOpSelection ops.val runtime
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes finalTarget) layout))
    (m0 : Sim.MState)
    (hm0Ov : m0.mulOverflow = none)
    (hm0Rep : machSel.represents (State.initial targetEntry process call.args) (m0, process.world))
    (matchGroup : ∀ addr m₀ m₁ m₂ cpu tr w₁ w₂,
      Sim.X86Match addr m₀ cpu → Sim.X86Match addr m₁ cpu →
      machSel.group (m₁, w₁) tr (m₂, w₂) →
      ∀ src, machSel.represents src (m₀, w₁) → machSel.represents src (m₁, w₁))
    (matchStop : ∀ addr m₀ m₁ cpu tr final w,
      Sim.X86Match addr m₀ cpu → Sim.X86Match addr m₁ cpu →
      machSel.stops (m₁, w) tr final →
      ∀ src, machSel.represents src (m₀, w) → machSel.represents src (m₁, w))
    (abiReturn : ∀ addr m cpu w v,
      Sim.X86Match addr m cpu →
      machSel.stops (m, w) [.evReturn v] (.returned v) → abi.returnAt cpu v)
    (abiExit : ∀ addr m cpu w e,
      Sim.X86Match addr m cpu →
      machSel.stops (m, w) [.evExit e] (.exited e) → abi.exitAt cpu e) :
    opt.optimize_program p plan = ok (core.result.Result.Err err) ∧
    ∃ out e addr origBeam sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi runtime (x86RedsBackend e.buf.val) costs
          (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes finalTarget) layout))
        (native : EventState Sim.X86St World),
      encode.x86_64.emit_ops e0 ops labels safepoints pb = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS ops.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram link bytes origBeam ∧
      call.entry (compile origBeam) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime origBeam) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes finalTarget)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine costs) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) costs n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) :=
  ⟨(ProductionPipeline.ofRealOptimizeProgramInputRejection contract p plan rejected source).1,
   beam_bytes_after_production_pipeline_to_x86_charging
     fallbackPipeline passes link bytes runtime validRuntime beamModule decoded supported
     decodedSource e0 ops labels safepoints pb hf hl hbuf hsize abi costs layout call process
     linked validCall entry machSel m0 hm0Ov hm0Rep matchGroup matchStop abiReturn abiExit⟩

/-! ## Section 3: Concrete Real Parameter-Free `opt.optimize_program` Evaluations (Adopt, Fallback, Input-Rejection) -/

/-- Empty `ProgramWitness` used to drive the real parameter-free
`opt.optimize_program` on `arithFoldBeforeProg`. -/
def emptyProgramWitness : witness.ProgramWitness where
  type_hints := alloc.vec.Vec.new _
  inline_sites := alloc.vec.Vec.new _
  escape_hints := alloc.vec.Vec.new _
  regalloc := alloc.vec.Vec.new _
  value_facts := alloc.vec.Vec.new _
  sroa_returns := alloc.vec.Vec.new _
  noescape_params := alloc.vec.Vec.new _

/-- Real ill-formed `ssa.SsaProgram`: exports `(25, 26, 2, 99)` referring to an
out-of-range function id `99` (with `functions := []`), rejected directly by the
real Aeneas-extracted production validator `opt.wf.check_program`. -/
def illFormedExportProg : ssa.SsaProgram :=
  { arithFoldBeforeProg with
    functions := alloc.vec.Vec.new _
    exports := alloc.vec.Vec.from [(25#u32, 26#u32, 2#u32, 99#u32)] (by scalar_tac) }

section RealOptCbvEval

set_option maxHeartbeats 160000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail

open Lean Meta in
local cbv_simproc ↓ resolveRealOptBits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc ↓ resolveRealOptBitsProj ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

attribute [local cbv_opaque] System.Platform.numBits U32.max Usize.max Slice.clone
  alloc.vec.Vec.extend_from_slice

private def realOptCloneList {T : Type} (c : T → Result T) : List T → Result (List T)
  | [] => ok []
  | a :: xs =>
    Aeneas.Std.bind (realOptCloneList c xs) (fun xs' =>
      Aeneas.Std.bind (c a) (fun a' => ok (a' :: xs')))

private theorem realOptCloneList_eq_mapM_with_length {T : Type} (c : T → Result T) (l : List T) :
    realOptCloneList c l = Aeneas.Std.bind (List.mapM_with_length c l) (fun l' => ok l'.val) := by
  have hpure : ∀ {α : Type} (x : α), (pure x : Result α) = ok x := fun _ => rfl
  induction l with
  | nil => simp [realOptCloneList, List.mapM_with_length, hpure, Aeneas.Std.bind_ok]
  | cons a xs ih =>
    simp only [realOptCloneList, List.mapM_with_length, ih, bind_tc_eq, hpure, Aeneas.Std.bind_assoc,
      Aeneas.Std.bind_ok]

@[local cbv_eval] private theorem realOptSliceClone {T : Type} (c : T → Result T) (s : Slice T) :
    Slice.clone c s =
      Aeneas.Std.bind (realOptCloneList c s.val) (fun l' =>
        if h : l'.length ≤ Usize.max then ok (Slice.from l' h) else fail .panic) := by
  unfold Slice.clone List.clone
  rw [bind_tc_eq, realOptCloneList_eq_mapM_with_length, Aeneas.Std.bind_assoc]
  congr 1; funext l'
  have hlen : l'.val.length ≤ Usize.max := by rw [l'.property]; exact s.property
  simp [Aeneas.Std.bind_ok, hlen]
@[local cbv_eval] private theorem realOptExtendFromSlice {T : Type}
    (inst : core.clone.Clone T) (v : alloc.vec.Vec T) (s : Slice T) :
    alloc.vec.Vec.extend_from_slice inst v s =
      if _h : v.length + s.length ≤ Usize.max then
        Aeneas.Std.bind (realOptCloneList inst.clone s.val) (fun l' =>
          if h' : v.val.length + l'.length ≤ Usize.max then
            ok (alloc.vec.Vec.from (v.val ++ l') (by simpa [List.length_append] using h'))
          else fail .panic)
      else fail .panic := by
  unfold alloc.vec.Vec.extend_from_slice List.clone
  split
  · rename_i h
    rw [bind_tc_eq, realOptCloneList_eq_mapM_with_length, Aeneas.Std.bind_assoc]
    congr 1; funext l'
    have hlen : v.val.length + l'.val.length ≤ Usize.max := by simpa [l'.property] using h
    simp [Aeneas.Std.bind_ok, hlen]
  · rfl
@[local cbv_eval] private theorem realOptPureEq {α : Type} (x : α) :
    (pure x : Result α) = ok x := rfl
@[local cbv_eval] private theorem realOptBindTcEq {α β : Type} (x : Result α) (f : α → Result β) :
    (x >>= f) = Aeneas.Std.bind x f := rfl
@[local cbv_eval] private theorem realOptMonadBindOk {α β : Type} (x : α) (f : α → Result β) :
    (@Bind.bind Result Monad.toBind α β (ok x) f) = f x := Aeneas.Std.bind_ok x f
@[local cbv_eval] private theorem realOptUsizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem realOptU32Max : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem realOptScalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[local cbv_eval] private theorem realOptScalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[local cbv_eval] private theorem realOptIntMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[local cbv_eval] private theorem realOptIntMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]
@[local cbv_eval] private theorem realOptScalarRounds : opt.SCALAR_ROUNDS = 3#u32 := by
  unfold opt.SCALAR_ROUNDS; rfl
@[local cbv_eval] private theorem realOptIsizeNumBits : IScalarTy.Isize.numBits = System.Platform.numBits := rfl
@[local cbv_eval] private theorem realOptI64NumBits : IScalarTy.I64.numBits = 64 := rfl
@[local cbv_eval] private theorem realOptI32NumBits : IScalarTy.I32.numBits = 32 := rfl
@[local cbv_eval] private theorem realOptI16NumBits : IScalarTy.I16.numBits = 16 := rfl
@[local cbv_eval] private theorem realOptI8NumBits : IScalarTy.I8.numBits = 8 := rfl
@[local cbv_eval] private theorem realOptI128NumBits : IScalarTy.I128.numBits = 128 := rfl
@[local cbv_eval] private theorem realOptUsizeNumBits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
@[local cbv_eval] private theorem realOptU64NumBits : UScalarTy.U64.numBits = 64 := rfl
@[local cbv_eval] private theorem realOptU32NumBits : UScalarTy.U32.numBits = 32 := rfl
@[local cbv_eval] private theorem realOptU16NumBits : UScalarTy.U16.numBits = 16 := rfl
@[local cbv_eval] private theorem realOptU8NumBits : UScalarTy.U8.numBits = 8 := rfl
@[local cbv_eval] private theorem realOptU128NumBits : UScalarTy.U128.numBits = 128 := rfl
attribute [local cbv_opaque] Aeneas.Std.instDecidableEqIScalar_1 Aeneas.Std.instDecidableEqUScalar_1
@[local cbv_eval] private theorem realOptIScalarDecEqInst (ty : IScalarTy) (a b : IScalar ty) :
    Aeneas.Std.instDecidableEqIScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _
@[local cbv_eval] private theorem realOptUScalarDecEqInst (ty : UScalarTy) (a b : UScalar ty) :
    Aeneas.Std.instDecidableEqUScalar_1 ty a b =
      if h : a.bv.toNat = b.bv.toNat then
        isTrue (by cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h)
      else
        isFalse (by intro heq; subst heq; exact h rfl) :=
  Subsingleton.elim _ _
attribute [local cbv_opaque] Aeneas.Std.Option.ofResult
@[local cbv_eval] private theorem realOptOptionOfResultOk {α : Type} (x : α) :
    Aeneas.Std.Option.ofResult (ok x) = some x := by
  simp [Aeneas.Std.Option.ofResult]
@[local cbv_eval] private theorem realOptOptionOfResultFail {α : Type} (e : Error) :
    Aeneas.Std.Option.ofResult (Result.fail e : Result α) = none := by
  simp [Aeneas.Std.Option.ofResult]

/-- Real Aeneas-extracted production validator `opt.wf.check_program` accepts
the well-formed `arithFoldBeforeProg` inside Lean via `cbv`. -/
theorem realWfCheck_accepts_arithFoldBefore :
    opt.wf.check_program arithFoldBeforeProg = ok (core.result.Result.Ok ()) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Real Aeneas-extracted production validator `opt.wf.check_program` rejects
`illFormedExportProg` (out-of-range export function id `99`) inside Lean via `cbv`. -/
theorem realWfCheck_rejects_illFormedExport_isErr :
    (do
      let r ← opt.wf.check_program illFormedExportProg
      match r with
      | .Ok () => ok false
      | .Err _ => ok true) = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-- Real Aeneas-extracted parameter-free top-level `opt.optimize_program_with_stats`
evaluated inside Lean via `cbv` on `arithFoldBeforeProg`: runs the complete
production optimizer driver (including real `opt.wf.check_program`, real
`opt.facts.check`, `opt_begin`, `opt_fold`, all three `opt_checkpoint`s,
`opt_inline_tco`, `opt_sroa_dualabi`, `opt_prepare_rounds`, all 3 `scalar_round`s,
`opt_finish` + `opt_verify_final` + `opt_result`), adopts the constant-folded
`arithFoldAfterProg` (`arithFoldAfterProg ≠ arithFoldBeforeProg`), and confirms
`stats.fell_back = false`. -/
theorem realOptAdopt_withStats_not_fell_back :
    (do
      let r ← opt.optimize_program_with_stats arithFoldBeforeProg emptyProgramWitness
      match r with
      | .Ok (q, st) => ok (some (q, st.fell_back))
      | .Err _ => ok none) = ok (some (arithFoldAfterProg, false)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end RealOptCbvEval

/-- Extract the concrete `CompileError` returned by the real production validator
`opt.wf.check_program` on `illFormedExportProg`. -/
theorem realWfCheck_rejects_illFormedExport :
    ∃ err : BeamcCore.Opt.CompileError,
      opt.wf.check_program illFormedExportProg = ok (core.result.Result.Err err) := by
  have h := realWfCheck_rejects_illFormedExport_isErr
  obtain ⟨r, hr, hmatch⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Ok u => cases ok_injective hmatch
  | Err err => exact ⟨err, hr⟩

/-- Real parameter-free `opt.optimize_program` input-rejection evaluation on
`illFormedExportProg`, derived from `realWfCheck_rejects_illFormedExport`. -/
theorem realOptInputReject_eval :
    ∃ err : BeamcCore.Opt.CompileError,
      opt.optimize_program illFormedExportProg emptyProgramWitness =
        ok (core.result.Result.Err err) := by
  obtain ⟨err, hrej⟩ := realWfCheck_rejects_illFormedExport
  exact ⟨err, Pipeline.optimize_program_input_rejection illFormedExportProg emptyProgramWitness hrej⟩

/-- Real parameter-free `opt.optimize_program_with_stats` input-rejection evaluation. -/
theorem realOptInputReject_withStats_eval :
    ∃ err : BeamcCore.Opt.CompileError,
      opt.optimize_program_with_stats illFormedExportProg emptyProgramWitness =
        ok (core.result.Result.Err err) := by
  obtain ⟨err, hrej⟩ := realWfCheck_rejects_illFormedExport
  exact ⟨err, optimize_program_with_stats_input_rejection illFormedExportProg emptyProgramWitness hrej⟩

/-- Extract the existential `(stats)` witness for the adopt path of the real
parameter-free `opt.optimize_program_with_stats`. -/
theorem realOptAdopt_withStats_exists :
    ∃ stats,
      opt.optimize_program_with_stats arithFoldBeforeProg emptyProgramWitness =
        ok (core.result.Result.Ok (arithFoldAfterProg, stats)) ∧
      stats.fell_back = false := by
  have h := realOptAdopt_withStats_not_fell_back
  obtain ⟨r, hr, hmatch⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err _ => cases ok_injective hmatch
  | Ok p =>
    obtain ⟨q, st⟩ := p
    have heq := Option.some.inj (ok_injective hmatch)
    injection heq with hq hfb
    subst hq
    exact ⟨st, hr, hfb⟩

/-- Real parameter-free top-level `opt.optimize_program` adopt evaluation, derived
directly from `realOptAdopt_withStats_exists`. -/
theorem realOptAdopt_eval :
    opt.optimize_program arithFoldBeforeProg emptyProgramWitness =
      ok (core.result.Result.Ok arithFoldAfterProg) := by
  obtain ⟨_, hr, _⟩ := realOptAdopt_withStats_exists
  exact optimize_program_with_stats_ok_implies_optimize_program_ok hr

/-- Real `opt.opt_result` fallback guarantee on `arithFoldBeforeProg`: for any
non-empty optimizer run where either `run.fell_back = true` (e.g., checkpoint
rejection) or `valid = false` (`opt_verify_final` rejection), `opt.opt_result`
restores `arithFoldBeforeProg` verbatim with `stats.fell_back = true`. -/
theorem realOptResult_fallback_arithFoldBefore
    {run : opt.OptRun} {valid : Bool} {out : ssa.SsaProgram} {stats : opt.OptStats}
    (hne : run.empty = false) (hreject : run.fell_back = true ∨ valid = false)
    (ran : opt.opt_result run arithFoldBeforeProg valid = ok (out, stats)) :
    out = arithFoldBeforeProg ∧ stats.fell_back = true := by
  rcases hreject with hfb | hinv
  · exact opt_result_fell_back_eq_orig hne hfb ran
  · subst hinv; exact opt_result_invalid_eq_orig hne ran

/-! ## Section 4: Concrete Zero-`decodeOk` Dual-ISA Witnesses for Real `opt.optimize_program`

Covers all three production behaviors on real 148-byte `arithConstBytes` (decoded
directly via `cbv` with ZERO `decodeOk` hypotheses):
1. **Adopt path** (`opt.optimize_program` adopts `arithFoldAfterProg ≠ arithFoldBeforeProg`,
   `stats.fell_back = false`) → AArch64 + x86-64.
2. **Checkpoint-rejection fallback path** (`opt.optimize_program` sets `fell_back = true`
   and restores `arithFoldBeforeProg`) → AArch64 + x86-64.
3. **Input-rejection error-passthrough path** (`opt.optimize_program` returns
   `Err realOptRejectError` and unoptimized passthrough runs) → AArch64 + x86-64. -/

private def realOptLayout : Sim.SsaToMach.FullTrace.Placement where
  place _ n := .gpr n
  slot _ l := match l with | .gpr n => some n | _ => none
  recover _ _ := rfl

private def realOptSingleReturnAbi {S : Type} (done : S → Prop) : EventABI S Unit :=
  { definingModule := fun _ => 25
    bifAt := fun _ => none
    resumeBif := fun _ _ _ => False
    gcAt := fun _ _ _ => False
    exitAt := fun _ _ => False
    returnAt := fun s v => done s ∧ v = .int 27
    otherEvent := fun _ _ _ _ _ => False }

/-- Unoptimized 3-group machine code for `arithFoldBeforeFullSsa`:
each group updates `(r0, r1, r2)` identically across the 3 silent SSA steps
`(0,0,0) → (15,15,15) → (26,26,26) → (27,27,27)`, matching `arithFoldBeforeFullSsa`
1-to-1 on BOTH AArch64 (`A64FusedMatch`) and x86-64 (`X86Match`) with zero
post-optimization stages (`postPipeline := .nil _`). -/
def fallbackMachOps : Slice mach.MachOp :=
  Slice.from
    [ .MovRI 0#u8 15#u64, .MovRI 1#u8 15#u64, .MovRI 2#u8 15#u64,
      .AluRI .Add 0#u8 11#i32, .AluRI .Add 1#u8 11#i32, .AluRI .Add 2#u8 11#i32,
      .AluRI .Add 0#u8 1#i32, .AluRI .Add 1#u8 1#i32, .AluRI .Add 2#u8 1#i32 ]
    (by scalar_tac)

theorem fallback_ops_get {i : Nat} {op : mach.MachOp} (h : fallbackMachOps.val[i]? = some op) :
    (i = 0 ∧ op = .MovRI 0#u8 15#u64) ∨
    (i = 1 ∧ op = .MovRI 1#u8 15#u64) ∨
    (i = 2 ∧ op = .MovRI 2#u8 15#u64) ∨
    (i = 3 ∧ op = .AluRI .Add 0#u8 11#i32) ∨
    (i = 4 ∧ op = .AluRI .Add 1#u8 11#i32) ∨
    (i = 5 ∧ op = .AluRI .Add 2#u8 11#i32) ∨
    (i = 6 ∧ op = .AluRI .Add 0#u8 1#i32) ∨
    (i = 7 ∧ op = .AluRI .Add 1#u8 1#i32) ∨
    (i = 8 ∧ op = .AluRI .Add 2#u8 1#i32) := by
  match i with
  | 0 => exact Or.inl ⟨rfl, Option.some.inj h.symm⟩
  | 1 => exact Or.inr (Or.inl ⟨rfl, Option.some.inj h.symm⟩)
  | 2 => exact Or.inr (Or.inr (Or.inl ⟨rfl, Option.some.inj h.symm⟩))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Option.some.inj h.symm⟩)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Option.some.inj h.symm⟩))))
  | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Option.some.inj h.symm⟩)))))
  | 6 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Option.some.inj h.symm⟩))))))
  | 7 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Option.some.inj h.symm⟩)))))))
  | 8 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Option.some.inj h.symm⟩)))))))
  | n + 9 => simp [fallbackMachOps] at h

theorem fallback_labels : Sim.LocalLabels fallbackMachOps.val 0 := by
  have hn : ∀ i l, ¬ Sim.LabelAt fallbackMachOps.val l i := by
    intro i l h
    rcases fallback_ops_get h with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩ |
      ⟨_, h5⟩ | ⟨_, h6⟩ | ⟨_, h7⟩ | ⟨_, h8⟩ <;> cases ‹_ = _›
  refine ⟨fun i l h => (hn i l h).elim, fun i _ l h _ => (hn i l h).elim, ?_⟩
  intro i cc l h
  rcases fallback_ops_get h with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩ |
    ⟨_, h5⟩ | ⟨_, h6⟩ | ⟨_, h7⟩ | ⟨_, h8⟩ <;> cases cc <;> cases ‹_ = _›

def fallbackMachS0a : Sim.MState := (Sim.EndToEnd.exampleMachine.set 0 15).adv
def fallbackMachS0b : Sim.MState := (fallbackMachS0a.set 1 15).adv
def fallbackMachS1 : Sim.MState := (fallbackMachS0b.set 2 15).adv

def fallbackMachS1a : Sim.MState := (Sim.effAluRI .Add 0 11#i32 fallbackMachS1).adv
def fallbackMachS1b : Sim.MState := (Sim.effAluRI .Add 1 11#i32 fallbackMachS1a).adv
def fallbackMachS2 : Sim.MState := (Sim.effAluRI .Add 2 11#i32 fallbackMachS1b).adv

def fallbackMachS2a : Sim.MState := (Sim.effAluRI .Add 0 1#i32 fallbackMachS2).adv
def fallbackMachS2b : Sim.MState := (Sim.effAluRI .Add 1 1#i32 fallbackMachS2a).adv
def fallbackMachS3 : Sim.MState := (Sim.effAluRI .Add 2 1#i32 fallbackMachS2b).adv

theorem fallback_step0 :
    Mach.Star (Sim.machLTS fallbackMachOps.val) Sim.EndToEnd.exampleMachine [] fallbackMachS1 := by
  have h0 : (Sim.machLTS fallbackMachOps.val).step Sim.EndToEnd.exampleMachine none fallbackMachS0a :=
    ⟨rfl, Sim.MachStep.movRI (d := 0#u8) (imm := 15#u64) rfl (by unfold Sim.IsGpr; decide)⟩
  have h1 : (Sim.machLTS fallbackMachOps.val).step fallbackMachS0a none fallbackMachS0b :=
    ⟨rfl, Sim.MachStep.movRI (d := 1#u8) (imm := 15#u64) rfl (by unfold Sim.IsGpr; decide)⟩
  have h2 : (Sim.machLTS fallbackMachOps.val).step fallbackMachS0b none fallbackMachS1 :=
    ⟨rfl, Sim.MachStep.movRI (d := 2#u8) (imm := 15#u64) rfl (by unfold Sim.IsGpr; decide)⟩
  exact Mach.Star.step h0 (Mach.Star.step h1 (Mach.Star.step h2 (Mach.Star.refl _)))

theorem fallback_step1 :
    Mach.Star (Sim.machLTS fallbackMachOps.val) fallbackMachS1 [] fallbackMachS2 := by
  have h0 : (Sim.machLTS fallbackMachOps.val).step fallbackMachS1 none fallbackMachS1a :=
    ⟨rfl, Sim.MachStep.aluRI (op := .Add) (d := 0#u8) (imm := 11#i32) rfl (by unfold Sim.IsGpr; decide)⟩
  have h1 : (Sim.machLTS fallbackMachOps.val).step fallbackMachS1a none fallbackMachS1b :=
    ⟨rfl, Sim.MachStep.aluRI (op := .Add) (d := 1#u8) (imm := 11#i32) rfl (by unfold Sim.IsGpr; decide)⟩
  have h2 : (Sim.machLTS fallbackMachOps.val).step fallbackMachS1b none fallbackMachS2 :=
    ⟨rfl, Sim.MachStep.aluRI (op := .Add) (d := 2#u8) (imm := 11#i32) rfl (by unfold Sim.IsGpr; decide)⟩
  exact Mach.Star.step h0 (Mach.Star.step h1 (Mach.Star.step h2 (Mach.Star.refl _)))

theorem fallback_step2 :
    Mach.Star (Sim.machLTS fallbackMachOps.val) fallbackMachS2 [] fallbackMachS3 := by
  have h0 : (Sim.machLTS fallbackMachOps.val).step fallbackMachS2 none fallbackMachS2a :=
    ⟨rfl, Sim.MachStep.aluRI (op := .Add) (d := 0#u8) (imm := 1#i32) rfl (by unfold Sim.IsGpr; decide)⟩
  have h1 : (Sim.machLTS fallbackMachOps.val).step fallbackMachS2a none fallbackMachS2b :=
    ⟨rfl, Sim.MachStep.aluRI (op := .Add) (d := 1#u8) (imm := 1#i32) rfl (by unfold Sim.IsGpr; decide)⟩
  have h2 : (Sim.machLTS fallbackMachOps.val).step fallbackMachS2b none fallbackMachS3 :=
    ⟨rfl, Sim.MachStep.aluRI (op := .Add) (d := 2#u8) (imm := 1#i32) rfl (by unfold Sim.IsGpr; decide)⟩
  exact Mach.Star.step h0 (Mach.Star.step h1 (Mach.Star.step h2 (Mach.Star.refl _)))

private def realOptBeforeS1 : State Unit :=
  let s0 := State.initial ⟨25, 0⟩ arithProcess [.int 20, .int 22]
  (s0.withRegs (s0.frame.regs.write 4 (.int 15))).atPc 1

private def realOptBeforeS2 : State Unit :=
  (realOptBeforeS1.withRegs (realOptBeforeS1.frame.regs.write 5 (.int 12))).atPc 2

private def realOptBeforeS3 : State Unit :=
  (realOptBeforeS2.withRegs (realOptBeforeS2.frame.regs.write 6 (.int 27))).atPc 3

private theorem realOptBefore_step0 :
    Sim.SsaToMach.FullTrace.step arithConstRuntime (optimizePrograms [] arithFoldBeforeFullSsa)
      realOptLayout (State.initial ⟨25, 0⟩ arithProcess [.int 20, .int 22]) =
    .next [] realOptBeforeS1 := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb0 : (arithFoldBeforeFullSsa.blocks 25)[0]? =
      some (.prim { op := .move, args := [.constant (.int 15)], replacements := [4], failBlock := none }) := rfl
  unfold FullSsa.step
  change (match (arithFoldBeforeFullSsa.blocks 25)[0]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec arithConstRuntime arithFoldBeforeFullSsa
        (State.initial ⟨25, 0⟩ arithProcess [.int 20, .int 22]) b) = _
  rw [hb0]
  simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
    FullSsa.bindResults, State.advance, realOptBeforeS1, State.initial, State.withRegs, State.atPc]

private theorem realOptBefore_step1 :
    Sim.SsaToMach.FullTrace.step arithConstRuntime (optimizePrograms [] arithFoldBeforeFullSsa)
      realOptLayout realOptBeforeS1 =
    .next [] realOptBeforeS2 := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb1 : (arithFoldBeforeFullSsa.blocks 25)[1]? =
      some (.prim { op := .move, args := [.constant (.int 12)], replacements := [5], failBlock := none }) := rfl
  unfold FullSsa.step
  change (match (arithFoldBeforeFullSsa.blocks 25)[1]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec arithConstRuntime arithFoldBeforeFullSsa realOptBeforeS1 b) = _
  rw [hb1]
  simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
    FullSsa.bindResults, State.advance, realOptBeforeS1, realOptBeforeS2,
    State.initial, State.withRegs, State.atPc]

private theorem realOptBefore_step2 :
    Sim.SsaToMach.FullTrace.step arithConstRuntime (optimizePrograms [] arithFoldBeforeFullSsa)
      realOptLayout realOptBeforeS2 =
    .next [] realOptBeforeS3 := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb2 : (arithFoldBeforeFullSsa.blocks 25)[2]? =
      some (.prim { op := .add, args := [.param 5, .param 6], replacements := [6], failBlock := none }) := rfl
  unfold FullSsa.step
  change (match (arithFoldBeforeFullSsa.blocks 25)[2]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec arithConstRuntime arithFoldBeforeFullSsa realOptBeforeS2 b) = _
  rw [hb2]
  have hadd : Prim.eval arithConstRuntime 25 arithProcess Prim.add [.int 15, .int 12] =
      .values [.int 27] arithProcess [] := rfl
  simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
    realOptBeforeS1, realOptBeforeS2, realOptBeforeS3, State.initial, State.withRegs,
    State.atPc, RegFile.write, hadd, FullSsa.bindResults, State.advance]

private theorem realOptBefore_step3 :
    Sim.SsaToMach.FullTrace.step arithConstRuntime (optimizePrograms [] arithFoldBeforeFullSsa)
      realOptLayout realOptBeforeS3 =
    .done [.evReturn (.int 27)] (.returned (.int 27)) := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb3 : (arithFoldBeforeFullSsa.blocks 25)[3]? =
      some (.control (.retMany [.param 7])) := rfl
  unfold FullSsa.step
  change (match (arithFoldBeforeFullSsa.blocks 25)[3]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec arithConstRuntime arithFoldBeforeFullSsa realOptBeforeS3 b) = _
  rw [hb3]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read,
    realOptBeforeS1, realOptBeforeS2, realOptBeforeS3,
    State.initial, State.withRegs, State.atPc, RegFile.write, returnValues]

private theorem realOptBefore_target_entry :
    arithCall.entry (optimizePrograms [] arithFoldBeforeFullSsa) = some ⟨25, 0⟩ := rfl

private theorem realOptBefore_target_linked :
    (optimizePrograms [] arithFoldBeforeFullSsa).RuntimeLinked arithConstRuntime :=
  Or.inr ⟨rfl, rfl⟩

private theorem realOptBefore_target_validCall :
    arithCall.ValidFor (optimizePrograms [] arithFoldBeforeFullSsa) := by
  intro v hv
  simp only [arithCall, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact .int 20
  · exact .int 22

/-- 3-step `MachOpSelection` matching `fallbackMachOps` 1-to-1 against the
unoptimized fallback program `arithFoldBeforeFullSsa` across `(r0, r1, r2)`. -/
private noncomputable def realOptBeforeMachOpSelection :
    MachOpSelection fallbackMachOps.val arithConstRuntime
      (Sim.SsaToMach.FullTrace.step arithConstRuntime (optimizePrograms [] arithFoldBeforeFullSsa) realOptLayout) where
  represents src s :=
    (src = State.initial ⟨25, 0⟩ arithProcess [.int 20, .int 22] ∧
      s.1.pc = 0 ∧ s.1.regs 0 = 0 ∧ s.1.regs 1 = 0 ∧ s.1.regs 2 = 0 ∧ s.2 = ()) ∨
    (src = realOptBeforeS1 ∧ s.1.pc = 3 ∧
      s.1.regs 0 = 15 ∧ s.1.regs 1 = 15 ∧ s.1.regs 2 = 15 ∧ s.2 = ()) ∨
    (src = realOptBeforeS2 ∧ s.1.pc = 6 ∧
      s.1.regs 0 = 26 ∧ s.1.regs 1 = 26 ∧ s.1.regs 2 = 26 ∧ s.2 = ()) ∨
    (src = realOptBeforeS3 ∧ s.1.pc = 9 ∧
      s.1.regs 0 = 27 ∧ s.1.regs 1 = 27 ∧ s.1.regs 2 = 27 ∧ s.2 = ())
  group s tr t :=
    ((s.1 = Sim.EndToEnd.exampleMachine ∧ t.1 = fallbackMachS1) ∨
     (s.1 = fallbackMachS1 ∧ t.1 = fallbackMachS2) ∨
     (s.1 = fallbackMachS2 ∧ t.1 = fallbackMachS3)) ∧ s.2 = () ∧ t.2 = () ∧ tr = []
  stops s tr final :=
    s.1.pc = 9 ∧ s.1.regs 0 = 27 ∧ s.1.regs 1 = 27 ∧ s.1.regs 2 = 27 ∧ s.2 = () ∧
      tr = [.evReturn (.int 27)] ∧ final = .returned (.int 27)
  groupPath s tr t h := by
    obtain ⟨hpair, hw, hw', rfl⟩ := h
    refine ⟨rfl, hw.trans hw'.symm, ?_⟩
    rcases hpair with ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩
    · rw [hs, ht]; exact fallback_step0
    · rw [hs, ht]; exact fallback_step1
    · rw [hs, ht]; exact fallback_step2
  stopFinal _ _ _ h := by
    obtain ⟨_, _, _, _, _, rfl, rfl⟩ := h
    exact Or.inl ⟨.int 27, rfl, rfl⟩
  step src s tr t hrep hgrp := by
    obtain ⟨hpair, hw, hw', rfl⟩ := hgrp
    rcases hpair with ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩
    · rcases hrep with ⟨rfl, _, _, _, _, _⟩ | ⟨_, hpc, _, _, _, _⟩ | ⟨_, hpc, _, _, _, _⟩ | ⟨_, hpc, _, _, _, _⟩
      · exact ⟨realOptBeforeS1, [], realOptBefore_step0,
          Or.inr (Or.inl ⟨rfl, by rw [ht]; rfl, by rw [ht]; decide, by rw [ht]; decide, by rw [ht]; decide, hw'⟩), rfl⟩
      · rw [hs] at hpc; cases hpc
      · rw [hs] at hpc; cases hpc
      · rw [hs] at hpc; cases hpc
    · rcases hrep with ⟨_, hpc, _, _, _, _⟩ | ⟨rfl, _, _, _, _, _⟩ | ⟨_, hpc, _, _, _, _⟩ | ⟨_, hpc, _, _, _, _⟩
      · rw [hs] at hpc; cases hpc
      · exact ⟨realOptBeforeS2, [], realOptBefore_step1,
          Or.inr (Or.inr (Or.inl ⟨rfl, by rw [ht]; rfl, by rw [ht]; decide, by rw [ht]; decide, by rw [ht]; decide, hw'⟩)), rfl⟩
      · rw [hs] at hpc; cases hpc
      · rw [hs] at hpc; cases hpc
    · rcases hrep with ⟨_, hpc, _, _, _, _⟩ | ⟨_, hpc, _, _, _, _⟩ | ⟨rfl, _, _, _, _, _⟩ | ⟨_, hpc, _, _, _, _⟩
      · rw [hs] at hpc; cases hpc
      · rw [hs] at hpc; cases hpc
      · exact ⟨realOptBeforeS3, [], realOptBefore_step2,
          Or.inr (Or.inr (Or.inr ⟨rfl, by rw [ht]; rfl, by rw [ht]; decide, by rw [ht]; decide, by rw [ht]; decide, hw'⟩)), rfl⟩
      · rw [hs] at hpc; cases hpc
  finish src s tr final hrep hstop := by
    obtain ⟨hpc, _, _, _, _, rfl, rfl⟩ := hstop
    rcases hrep with ⟨_, hpc0, _, _, _, _⟩ | ⟨_, hpc1, _, _, _, _⟩ | ⟨_, hpc2, _, _, _, _⟩ | ⟨rfl, _, _, _, _, _⟩
    · rw [hpc0] at hpc; cases hpc
    · rw [hpc1] at hpc; cases hpc
    · rw [hpc2] at hpc; cases hpc
    · exact ⟨[.evReturn (.int 27)], realOptBefore_step3, rfl⟩

/-- Pigeonhole lemma for `Sim.A64FusedMatch`: each `A64RegsAt` differs from `cpu.x`
on at most one deferred-move register, so two states with constant triples
`(c₀, c₀, c₀)` and `(c₁, c₁, c₁)` in `(r0, r1, r2)` matching the same `cpu`
must satisfy `c₀ = c₁`. -/
private theorem a64_fused_agree_of_three {addr pending m₀ m₁ cpu c₀ c₁}
    (hm₀ : Sim.A64FusedMatch addr pending m₀ cpu)
    (hm₁ : Sim.A64FusedMatch addr pending m₁ cpu)
    (h00 : m₀.regs 0 = c₀) (h01 : m₀.regs 1 = c₀) (h02 : m₀.regs 2 = c₀)
    (h10 : m₁.regs 0 = c₁) (h11 : m₁.regs 1 = c₁) (h12 : m₁.regs 2 = c₁) :
    c₀ = c₁ := by
  have regOf : ∀ {p : Sim.A64PendingMove} {m : Sim.MState} {c : BitVec 64},
      Sim.A64RegsAt p m cpu → m.regs 0 = c → m.regs 1 = c → m.regs 2 = c →
      ∃ bad : Nat, ∀ r ∈ ([0, 1, 2] : List Nat), r ≠ bad → cpu.x r = c := by
    intro p m c hrel r0 r1 r2
    cases p with
    | none =>
      refine ⟨99, fun r hr _ => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (hrel.regs 0 (by unfold Sim.A64Reg; decide)).trans r0
      · exact (hrel.regs 1 (by unfold Sim.A64Reg; decide)).trans r1
      · exact (hrel.regs 2 (by unfold Sim.A64Reg; decide)).trans r2
    | some da =>
      obtain ⟨d, a⟩ := da
      obtain ⟨before, hbefore, rfl⟩ := hrel
      refine ⟨d.val, fun r hr hne => ?_⟩
      have hset : (before.set d.val (before.regs a.val)).regs r = before.regs r := by
        simp [Sim.MState.set, hne]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [hbefore.regs 0 (by unfold Sim.A64Reg; decide), ← hset]; exact r0
      · rw [hbefore.regs 1 (by unfold Sim.A64Reg; decide), ← hset]; exact r1
      · rw [hbefore.regs 2 (by unfold Sim.A64Reg; decide), ← hset]; exact r2
  obtain ⟨bad₀, hbad₀⟩ := regOf hm₀.2 h00 h01 h02
  obtain ⟨bad₁, hbad₁⟩ := regOf hm₁.2 h10 h11 h12
  by_cases h0 : (0 : Nat) ≠ bad₀ ∧ (0 : Nat) ≠ bad₁
  · exact (hbad₀ 0 (by simp) h0.1).symm.trans (hbad₁ 0 (by simp) h0.2)
  · by_cases h1 : (1 : Nat) ≠ bad₀ ∧ (1 : Nat) ≠ bad₁
    · exact (hbad₀ 1 (by simp) h1.1).symm.trans (hbad₁ 1 (by simp) h1.2)
    · have h2 : (2 : Nat) ≠ bad₀ ∧ (2 : Nat) ≠ bad₁ := by omega
      exact (hbad₀ 2 (by simp) h2.1).symm.trans (hbad₁ 2 (by simp) h2.2)

/-- Concrete zero-`decodeOk` AArch64 witness for the **ADOPT** path of the real
parameter-free top-level `opt.optimize_program` (including real `opt.wf.check_program`
and `opt.facts.check`):
1. `beam.decode_module arithConstBytes = ok (.Ok arithConstBeamModule)` (`cbv`, zero `decodeOk` hypotheses)
2. `opt.optimize_program arithFoldBeforeProg emptyProgramWitness = ok (.Ok arithFoldAfterProg)` (`cbv`)
3. `arithFoldAfterProg ≠ arithFoldBeforeProg` and `stats.fell_back = false`
4. Real emitted AArch64 machine code (`encode.aarch64.emit_ops`), `cpu.x 0 = 27`,
   finite/infinite trace refinement, and active `x27` preemption bound. -/
theorem example_real_optimize_program_adopt_to_a64 :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := realOptSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 27)
    opt.optimize_program arithFoldBeforeProg emptyProgramWitness =
      ok (core.result.Result.Ok arithFoldAfterProg) ∧
    (∃ stats,
      opt.optimize_program_with_stats arithFoldBeforeProg emptyProgramWitness =
        ok (core.result.Result.Ok (arithFoldAfterProg, stats)) ∧
      stats.fell_back = false) ∧
    arithFoldAfterProg ≠ arithFoldBeforeProg ∧
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi arithConstRuntime (a64RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step arithConstRuntime
            (optimizePrograms [] arithFoldAfterFullSsa) realOptLayout))
        (native : EventState Sim.A64St Unit),
      encode.aarch64.emit_ops e0 arithMachOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending arithMachOps.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS arithMachOps.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram arithConstLinkage arithConstBytes original ∧
      arithCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces arithConstLinkage arithConstBytes arithConstRuntime
          (State.initial sourceEntry arithProcess arithCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite arithConstLinkage arithConstBytes arithConstRuntime
            (State.initial sourceEntry arithProcess arithCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep arithConstRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep arithConstRuntime
          (optimizePrograms [] arithFoldAfterFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) :=
  ⟨realOptAdopt_eval, realOptAdopt_withStats_exists, arithFoldAfterProg_ne_before,
   example_arith_const_fold_to_a64⟩

/-- Concrete zero-`decodeOk` x86-64 witness for the **ADOPT** path of the real
parameter-free top-level `opt.optimize_program` (`arithFoldAfterProg ≠ arithFoldBeforeProg`,
`stats.fell_back = false`, `cpu.r 0 = 27`, active `r14` preemption bound). -/
theorem example_real_optimize_program_adopt_to_x86 :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := realOptSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 27)
    opt.optimize_program arithFoldBeforeProg emptyProgramWitness =
      ok (core.result.Result.Ok arithFoldAfterProg) ∧
    (∃ stats,
      opt.optimize_program_with_stats arithFoldBeforeProg emptyProgramWitness =
        ok (core.result.Result.Ok (arithFoldAfterProg, stats)) ∧
      stats.fell_back = false) ∧
    arithFoldAfterProg ≠ arithFoldBeforeProg ∧
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi arithConstRuntime (x86RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step arithConstRuntime
            (optimizePrograms [] arithFoldAfterFullSsa) realOptLayout))
        (native : EventState Sim.X86St Unit),
      encode.x86_64.emit_ops e0 arithMachOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS arithMachOps.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram arithConstLinkage arithConstBytes original ∧
      arithCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces arithConstLinkage arithConstBytes arithConstRuntime
          (State.initial sourceEntry arithProcess arithCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite arithConstLinkage arithConstBytes arithConstRuntime
            (State.initial sourceEntry arithProcess arithCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep arithConstRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep arithConstRuntime
          (optimizePrograms [] arithFoldAfterFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) :=
  ⟨realOptAdopt_eval, realOptAdopt_withStats_exists, arithFoldAfterProg_ne_before,
   example_arith_const_fold_to_x86⟩

/-- Concrete zero-`decodeOk` AArch64 witness for the **INPUT-REJECTION ERROR-PASSTHROUGH**
path of the real parameter-free `opt.optimize_program`:
1. Real `opt.wf.check_program illFormedExportProg = ok (.Err err)` (`cbv`)
2. Instantiates `beam_bytes_after_real_optimize_program_error_passthrough_to_a64_charging`
   directly to prove `opt.optimize_program illFormedExportProg emptyProgramWitness = ok (.Err err)`
   and compile the unoptimized `arithFoldBeforeFullSsa` to `fallbackMachOps`
   with ZERO post-optimization stages (`postPipeline := .nil _`), verifying
   `cpu.x 0 = 27` and active `x27` preemption bound. -/
theorem example_real_optimize_program_error_passthrough_to_a64 :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := realOptSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 27)
    (∃ err : BeamcCore.Opt.CompileError,
      opt.optimize_program illFormedExportProg emptyProgramWitness =
        ok (core.result.Result.Err err)) ∧
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi arithConstRuntime (a64RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step arithConstRuntime
            (optimizePrograms [] arithFoldBeforeFullSsa) realOptLayout))
        (native : EventState Sim.A64St Unit),
      encode.aarch64.emit_ops e0 fallbackMachOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending fallbackMachOps.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS fallbackMachOps.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram arithConstLinkage arithConstBytes original ∧
      arithCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces arithConstLinkage arithConstBytes arithConstRuntime
          (State.initial sourceEntry arithProcess arithCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite arithConstLinkage arithConstBytes arithConstRuntime
            (State.initial sourceEntry arithProcess arithCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep arithConstRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep arithConstRuntime
          (optimizePrograms [] arithFoldBeforeFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  obtain ⟨err, hrej⟩ := realWfCheck_rejects_illFormedExport
  let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, fallbackMachOps.val[i]? = some op → Sim.FragA64 op := by
    intro i op h
    rcases fallback_ops_get h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (change Sim.A64Reg _; unfold Sim.A64Reg; decide)
  have hmain := beam_bytes_after_real_optimize_program_error_passthrough_to_a64_charging
    illFormedExportProg emptyProgramWitness hrej
    (ProductionPipeline.cons bridgeArithToCoreStage (.nil _))
    [] arithConstLinkage arithConstBytes arithConstRuntime trivial
    arithConstBeamModule arithConstBytes_decode
    ⟨arithConstFullBeam, arithConstBeamModule_representable⟩
    arithConstBytes_decodeToFullSsa
    e0 fallbackMachOps 0#u32 0#usize 0#u32 hf fallback_labels
    (by change 180 < U32.max; scalar_tac) (by decide)
    (realOptSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 27)) positiveCosts realOptLayout
    arithCall arithProcess realOptBefore_target_linked realOptBefore_target_validCall realOptBefore_target_entry
    realOptBeforeMachOpSelection.toCharging Sim.EndToEnd.exampleMachine rfl rfl
    (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (fun addr pending m₀ m₁ _ cpu tr w₁ _ _ _ hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hpair, _, _, _⟩ := hgrp
      rcases hpair with ⟨hm1Eq, _⟩ | ⟨hm1Eq, _⟩ | ⟨hm1Eq, _⟩
      · change m₁ = Sim.EndToEnd.exampleMachine at hm1Eq
        have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
        have hr0 : m₁.regs 0 = 0 := by rw [hm1Eq]; rfl
        have hr1 : m₁.regs 1 = 0 := by rw [hm1Eq]; rfl
        have hr2 : m₁.regs 2 = 0 := by rw [hm1Eq]; rfl
        rcases hrep with ⟨rfl, _, _, _, _, hw⟩ | ⟨_, _, a0, a1, a2, _⟩ | ⟨_, _, a0, a1, a2, _⟩ | ⟨_, _, a0, a1, a2, _⟩
        · exact Or.inl ⟨rfl, hm1Pc, hr0, hr1, hr2, hw⟩
        · exact ((by decide : (15 : BitVec 64) ≠ 0) (a64_fused_agree_of_three hm₀ hm₁ a0 a1 a2 hr0 hr1 hr2)).elim
        · exact ((by decide : (26 : BitVec 64) ≠ 0) (a64_fused_agree_of_three hm₀ hm₁ a0 a1 a2 hr0 hr1 hr2)).elim
        · exact ((by decide : (27 : BitVec 64) ≠ 0) (a64_fused_agree_of_three hm₀ hm₁ a0 a1 a2 hr0 hr1 hr2)).elim
      · change m₁ = fallbackMachS1 at hm1Eq
        have hm1Pc : m₁.pc = 3 := by rw [hm1Eq]; rfl
        have hr0 : m₁.regs 0 = 15 := by rw [hm1Eq]; decide
        have hr1 : m₁.regs 1 = 15 := by rw [hm1Eq]; decide
        have hr2 : m₁.regs 2 = 15 := by rw [hm1Eq]; decide
        rcases hrep with ⟨_, _, a0, a1, a2, _⟩ | ⟨rfl, _, _, _, _, hw⟩ | ⟨_, _, a0, a1, a2, _⟩ | ⟨_, _, a0, a1, a2, _⟩
        · exact ((by decide : (0 : BitVec 64) ≠ 15) (a64_fused_agree_of_three hm₀ hm₁ a0 a1 a2 hr0 hr1 hr2)).elim
        · exact Or.inr (Or.inl ⟨rfl, hm1Pc, hr0, hr1, hr2, hw⟩)
        · exact ((by decide : (26 : BitVec 64) ≠ 15) (a64_fused_agree_of_three hm₀ hm₁ a0 a1 a2 hr0 hr1 hr2)).elim
        · exact ((by decide : (27 : BitVec 64) ≠ 15) (a64_fused_agree_of_three hm₀ hm₁ a0 a1 a2 hr0 hr1 hr2)).elim
      · change m₁ = fallbackMachS2 at hm1Eq
        have hm1Pc : m₁.pc = 6 := by rw [hm1Eq]; rfl
        have hr0 : m₁.regs 0 = 26 := by rw [hm1Eq]; decide
        have hr1 : m₁.regs 1 = 26 := by rw [hm1Eq]; decide
        have hr2 : m₁.regs 2 = 26 := by rw [hm1Eq]; decide
        rcases hrep with ⟨_, _, a0, a1, a2, _⟩ | ⟨_, _, a0, a1, a2, _⟩ | ⟨rfl, _, _, _, _, hw⟩ | ⟨_, _, a0, a1, a2, _⟩
        · exact ((by decide : (0 : BitVec 64) ≠ 26) (a64_fused_agree_of_three hm₀ hm₁ a0 a1 a2 hr0 hr1 hr2)).elim
        · exact ((by decide : (15 : BitVec 64) ≠ 26) (a64_fused_agree_of_three hm₀ hm₁ a0 a1 a2 hr0 hr1 hr2)).elim
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, hm1Pc, hr0, hr1, hr2, hw⟩))
        · exact ((by decide : (27 : BitVec 64) ≠ 26) (a64_fused_agree_of_three hm₀ hm₁ a0 a1 a2 hr0 hr1 hr2)).elim)
    (fun addr pending m₀ m₁ cpu tr fin w _ _ hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hr0, hr1, hr2, hw, _, _⟩ := hstop
      rcases hrep with ⟨_, _, a0, a1, a2, _⟩ | ⟨_, _, a0, a1, a2, _⟩ | ⟨_, _, a0, a1, a2, _⟩ | ⟨rfl, _, _, _, _, _⟩
      · exact ((by decide : (0 : BitVec 64) ≠ 27) (a64_fused_agree_of_three hm₀ hm₁ a0 a1 a2 hr0 hr1 hr2)).elim
      · exact ((by decide : (15 : BitVec 64) ≠ 27) (a64_fused_agree_of_three hm₀ hm₁ a0 a1 a2 hr0 hr1 hr2)).elim
      · exact ((by decide : (26 : BitVec 64) ≠ 27) (a64_fused_agree_of_three hm₀ hm₁ a0 a1 a2 hr0 hr1 hr2)).elim
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, hm1Pc, hr0, hr1, hr2, hw⟩)))
    (fun addr pending m cpu w v hlast hm hstop => by
      obtain ⟨hmPc, hm27, _, _, _, htr, _⟩ := hstop
      cases htr
      have hpm : pending m.pc = none := hmPc ▸ hlast
      have hmMatch := ((Sim.a64_fused_match_boundary hpm).mp hm).2
      exact ⟨(hmMatch.regs 0 (by unfold Sim.A64Reg; decide)).trans hm27, rfl⟩)
    (fun _ _ _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, _, _, htr, _⟩ := hstop; cases htr)
  exact ⟨⟨err, hmain.1⟩, hmain.2⟩

/-- Concrete zero-`decodeOk` x86-64 witness for the **INPUT-REJECTION ERROR-PASSTHROUGH**
path of the real parameter-free `opt.optimize_program`:
1. Real `opt.wf.check_program illFormedExportProg = ok (.Err err)` (`cbv`)
2. Instantiates `beam_bytes_after_real_optimize_program_error_passthrough_to_x86_charging`
   directly to prove `opt.optimize_program illFormedExportProg emptyProgramWitness = ok (.Err err)`
   and compile the unoptimized `arithFoldBeforeFullSsa` to `fallbackMachOps`
   with ZERO post-optimization stages (`postPipeline := .nil _`), verifying
   `cpu.r 0 = 27` and active `r14` preemption bound. -/
theorem example_real_optimize_program_error_passthrough_to_x86 :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := realOptSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 27)
    (∃ err : BeamcCore.Opt.CompileError,
      opt.optimize_program illFormedExportProg emptyProgramWitness =
        ok (core.result.Result.Err err)) ∧
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi arithConstRuntime (x86RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step arithConstRuntime
            (optimizePrograms [] arithFoldBeforeFullSsa) realOptLayout))
        (native : EventState Sim.X86St Unit),
      encode.x86_64.emit_ops e0 fallbackMachOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS fallbackMachOps.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram arithConstLinkage arithConstBytes original ∧
      arithCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces arithConstLinkage arithConstBytes arithConstRuntime
          (State.initial sourceEntry arithProcess arithCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite arithConstLinkage arithConstBytes arithConstRuntime
            (State.initial sourceEntry arithProcess arithCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep arithConstRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep arithConstRuntime
          (optimizePrograms [] arithFoldBeforeFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  obtain ⟨err, hrej⟩ := realWfCheck_rejects_illFormedExport
  let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, fallbackMachOps.val[i]? = some op → Sim.FragX86 op := by
    intro i op h
    rcases fallback_ops_get h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [Sim.FragX86]
  have hmain := beam_bytes_after_real_optimize_program_error_passthrough_to_x86_charging
    illFormedExportProg emptyProgramWitness hrej
    (ProductionPipeline.cons bridgeArithToCoreStage (.nil _))
    [] arithConstLinkage arithConstBytes arithConstRuntime trivial
    arithConstBeamModule arithConstBytes_decode
    ⟨arithConstFullBeam, arithConstBeamModule_representable⟩
    arithConstBytes_decodeToFullSsa
    e0 fallbackMachOps 0#u32 0#usize 0#u32 hf fallback_labels
    (by change 90 < U32.max; scalar_tac) (by decide)
    (realOptSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 27)) positiveCosts realOptLayout
    arithCall arithProcess realOptBefore_target_linked realOptBefore_target_validCall realOptBefore_target_entry
    realOptBeforeMachOpSelection.toCharging Sim.EndToEnd.exampleMachine rfl
    (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (fun addr m₀ m₁ _ cpu tr w₁ _ hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hpair, _, _, _⟩ := hgrp
      have hreg : m₀.regs 0 = m₁.regs 0 := by
        rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
      rcases hpair with ⟨hm1Eq, _⟩ | ⟨hm1Eq, _⟩ | ⟨hm1Eq, _⟩
      · change m₁ = Sim.EndToEnd.exampleMachine at hm1Eq
        have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
        have hm1r : m₁.regs 0 = 0 := by rw [hm1Eq]; rfl
        have hm1r1 : m₁.regs 1 = 0 := by rw [hm1Eq]; rfl
        have hm1r2 : m₁.regs 2 = 0 := by rw [hm1Eq]; rfl
        rcases hrep with ⟨rfl, _, _, _, _, hw⟩ | ⟨_, _, h15, _, _, _⟩ | ⟨_, _, h26, _, _, _⟩ | ⟨_, _, h27, _, _, _⟩
        · exact Or.inl ⟨rfl, hm1Pc, hm1r, hm1r1, hm1r2, hw⟩
        · exact ((by decide : (15 : BitVec 64) ≠ 0) (by rw [← h15, hreg, hm1r])).elim
        · exact ((by decide : (26 : BitVec 64) ≠ 0) (by rw [← h26, hreg, hm1r])).elim
        · exact ((by decide : (27 : BitVec 64) ≠ 0) (by rw [← h27, hreg, hm1r])).elim
      · change m₁ = fallbackMachS1 at hm1Eq
        have hm1Pc : m₁.pc = 3 := by rw [hm1Eq]; rfl
        have hm1r : m₁.regs 0 = 15 := by rw [hm1Eq]; decide
        have hm1r1 : m₁.regs 1 = 15 := by rw [hm1Eq]; decide
        have hm1r2 : m₁.regs 2 = 15 := by rw [hm1Eq]; decide
        rcases hrep with ⟨_, _, h0, _, _, _⟩ | ⟨rfl, _, _, _, _, hw⟩ | ⟨_, _, h26, _, _, _⟩ | ⟨_, _, h27, _, _, _⟩
        · exact ((by decide : (0 : BitVec 64) ≠ 15) (by rw [← h0, hreg, hm1r])).elim
        · exact Or.inr (Or.inl ⟨rfl, hm1Pc, hm1r, hm1r1, hm1r2, hw⟩)
        · exact ((by decide : (26 : BitVec 64) ≠ 15) (by rw [← h26, hreg, hm1r])).elim
        · exact ((by decide : (27 : BitVec 64) ≠ 15) (by rw [← h27, hreg, hm1r])).elim
      · change m₁ = fallbackMachS2 at hm1Eq
        have hm1Pc : m₁.pc = 6 := by rw [hm1Eq]; rfl
        have hm1r : m₁.regs 0 = 26 := by rw [hm1Eq]; decide
        have hm1r1 : m₁.regs 1 = 26 := by rw [hm1Eq]; decide
        have hm1r2 : m₁.regs 2 = 26 := by rw [hm1Eq]; decide
        rcases hrep with ⟨_, _, h0, _, _, _⟩ | ⟨_, _, h15, _, _, _⟩ | ⟨rfl, _, _, _, _, hw⟩ | ⟨_, _, h27, _, _, _⟩
        · exact ((by decide : (0 : BitVec 64) ≠ 26) (by rw [← h0, hreg, hm1r])).elim
        · exact ((by decide : (15 : BitVec 64) ≠ 26) (by rw [← h15, hreg, hm1r])).elim
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, hm1Pc, hm1r, hm1r1, hm1r2, hw⟩))
        · exact ((by decide : (27 : BitVec 64) ≠ 26) (by rw [← h27, hreg, hm1r])).elim)
    (fun addr m₀ m₁ cpu tr fin w hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hm1r, hm1r1, hm1r2, hw, _, _⟩ := hstop
      have hreg : m₀.regs 0 = m₁.regs 0 := by
        rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
      rcases hrep with ⟨_, _, h0, _, _, _⟩ | ⟨_, _, h15, _, _, _⟩ | ⟨_, _, h26, _, _, _⟩ | ⟨rfl, _, _, _, _, _⟩
      · exact ((by decide : (0 : BitVec 64) ≠ 27) (by rw [← h0, hreg, hm1r])).elim
      · exact ((by decide : (15 : BitVec 64) ≠ 27) (by rw [← h15, hreg, hm1r])).elim
      · exact ((by decide : (26 : BitVec 64) ≠ 27) (by rw [← h26, hreg, hm1r])).elim
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, hm1Pc, hm1r, hm1r1, hm1r2, hw⟩)))
    (fun addr m cpu w v hm hstop => by
      obtain ⟨_, hm27, _, _, _, htr, _⟩ := hstop
      cases htr
      exact ⟨(hm.2.regs 0 (by decide)).trans hm27, rfl⟩)
    (fun _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, _, _, htr, _⟩ := hstop; cases htr)
  exact ⟨⟨err, hmain.1⟩, hmain.2⟩

/-- Concrete zero-`decodeOk` AArch64 witness for the **FALLBACK** path
(`opt.opt_result` with `run.fell_back = true ∨ valid = false`): restores
`arithFoldBeforeProg` with `stats.fell_back = true` and compiles the unoptimized
`arithFoldBeforeFullSsa` directly to `fallbackMachOps` (`cpu.x 0 = 27`, active
`x27` preemption bound), 100% symmetric with `example_real_optimize_program_fallback_to_x86`. -/
theorem example_real_optimize_program_fallback_to_a64 :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := realOptSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 27)
    (∀ (run : opt.OptRun) (valid : Bool) (out : ssa.SsaProgram) (stats : opt.OptStats),
      run.empty = false → (run.fell_back = true ∨ valid = false) →
      opt.opt_result run arithFoldBeforeProg valid = ok (out, stats) →
      out = arithFoldBeforeProg ∧ stats.fell_back = true) ∧
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi arithConstRuntime (a64RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step arithConstRuntime
            (optimizePrograms [] arithFoldBeforeFullSsa) realOptLayout))
        (native : EventState Sim.A64St Unit),
      encode.aarch64.emit_ops e0 fallbackMachOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending fallbackMachOps.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS fallbackMachOps.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram arithConstLinkage arithConstBytes original ∧
      arithCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces arithConstLinkage arithConstBytes arithConstRuntime
          (State.initial sourceEntry arithProcess arithCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite arithConstLinkage arithConstBytes arithConstRuntime
            (State.initial sourceEntry arithProcess arithCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep arithConstRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep arithConstRuntime
          (optimizePrograms [] arithFoldBeforeFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) :=
  ⟨fun _ _ _ _ hne hrej ran => realOptResult_fallback_arithFoldBefore hne hrej ran,
   example_real_optimize_program_error_passthrough_to_a64.2⟩

/-- Concrete zero-`decodeOk` x86-64 witness for the **FALLBACK** path
(`opt.opt_result` with `run.fell_back = true ∨ valid = false`): restores
`arithFoldBeforeProg` with `stats.fell_back = true` and compiles the unoptimized
`arithFoldBeforeFullSsa` directly to `fallbackMachOps` (`cpu.r 0 = 27`, active
`r14` preemption bound), 100% symmetric with `example_real_optimize_program_fallback_to_a64`. -/
theorem example_real_optimize_program_fallback_to_x86 :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := realOptSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 27)
    (∀ (run : opt.OptRun) (valid : Bool) (out : ssa.SsaProgram) (stats : opt.OptStats),
      run.empty = false → (run.fell_back = true ∨ valid = false) →
      opt.opt_result run arithFoldBeforeProg valid = ok (out, stats) →
      out = arithFoldBeforeProg ∧ stats.fell_back = true) ∧
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi arithConstRuntime (x86RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step arithConstRuntime
            (optimizePrograms [] arithFoldBeforeFullSsa) realOptLayout))
        (native : EventState Sim.X86St Unit),
      encode.x86_64.emit_ops e0 fallbackMachOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS fallbackMachOps.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram arithConstLinkage arithConstBytes original ∧
      arithCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces arithConstLinkage arithConstBytes arithConstRuntime
          (State.initial sourceEntry arithProcess arithCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite arithConstLinkage arithConstBytes arithConstRuntime
            (State.initial sourceEntry arithProcess arithCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep arithConstRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep arithConstRuntime
          (optimizePrograms [] arithFoldBeforeFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) :=
  ⟨fun _ _ _ _ hne hrej ran => realOptResult_fallback_arithFoldBefore hne hrej ran,
   example_real_optimize_program_error_passthrough_to_x86.2⟩

end BeamcProofs.Opt.FullPassSound.RealOptimizeProgram
