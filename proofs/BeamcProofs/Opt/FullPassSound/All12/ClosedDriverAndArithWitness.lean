import BeamcProofs.Opt.FullPassSound.All12.ProductionDriverStages

namespace BeamcProofs.Opt.FullPassSound.ProductionDriverStages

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

/-! ## Section 1: Closed `*Closed` Stage Constructors for All 10 Transformative `BeamcCore.Opt.Stages` Drivers

Each `*Closed` constructor automatically discharges:
- `StageBoundary` via `StageBoundary.ofCorePrograms` (from atom table, closure signature, and export agreement),
- `PreemptionCertificate` via `preemption_of_core_lowering`, and
- `InfiniteTraceRefinesAt` via `StageProgress.ofCoreLoweringPaired` (`PairedStepProgress`),
leaving zero hand-written `StageBoundary`, `StageProgress`, or `PreemptionCertificate` obligations. -/

/-- Closed `opt.opt_fold` stage constructor. -/
theorem ProductionOptStage.ofOptFoldClosed {contract : ProgramPassContract}
    {run out : opt.OptRun} (ran : opt.opt_fold run = ok out)
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (sourceLowered : CoreToFullSsa.program run.p external = some (program run.p))
    (targetLowered : CoreToFullSsa.program out.p external = some (program out.p))
    (hAtoms : out.p.atom_table = run.p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink out.p).funs =
      funSignatures (CoreToFullSsa.programLink run.p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program out.p)).isSome = (call.entry (program run.p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program run.p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program run.p) →
        call.entry (program out.p) = some t →
        call.entry (program run.p) = some s →
        (∃ initial : ssa.SsaProgram → State World,
          initial run.p = State.initial s process call.args ∧
          initial out.p = State.initial t process call.args ∧
          (∀ {p q facts next i}, opt.fold.fold_function p i facts true = ok (q, next) →
            Pipeline.Between runtime program initial p q) ∧
          Pipeline.CleanupLink runtime program initial) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program run.p) (program out.p) related rank
            (State.initial s process call.args) (State.initial t process call.args))) :
    ProductionOptStage contract (program run.p) (program out.p) :=
  ProductionOptStage.ofOptFold ran program targetLowered
    (StageBoundary.ofCorePrograms sourceLowered targetLowered hAtoms hSigs hExports)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs =>
      (links runtime valid linked call process validCall ht hs).1)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, _, entry, stepProgress⟩ :=
        (links runtime valid linked call process validCall ht hs).2
      exact infinite_refines_of_paired_stutter entry stepProgress)

/-- Closed `opt.opt_inline` stage constructor. -/
theorem ProductionOptStage.ofOptInlineClosed {contract : ProgramPassContract}
    {run out : opt.OptRun} (ran : opt.opt_inline run = ok out)
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (sourceLowered : CoreToFullSsa.program run.p external = some (program run.p))
    (targetLowered : CoreToFullSsa.program out.p external = some (program out.p))
    (hAtoms : out.p.atom_table = run.p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink out.p).funs =
      funSignatures (CoreToFullSsa.programLink run.p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program out.p)).isSome = (call.entry (program run.p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program run.p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program run.p) →
        call.entry (program out.p) = some t →
        call.entry (program run.p) = some s →
        (∃ initial : ssa.SsaProgram → State World,
          initial run.p = State.initial s process call.args ∧
          initial out.p = State.initial t process call.args ∧
          ∀ {p q facts next key}, InlineSite.Production p q facts next key →
            ∃ related : State World → State World → Prop,
              related (initial p) (initial q) ∧
              ∀ (edit : InlineSite.Production p q facts next key) u v,
                ProgramSimulation.PairedReachable (FullSsa.step runtime (program p))
                  (FullSsa.step runtime (program q)) (initial p) (initial q) u v →
                related u v →
                InlineRefinement.Site runtime (program p) (program q) edit related u v) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program run.p) (program out.p) related rank
            (State.initial s process call.args) (State.initial t process call.args))) :
    ProductionOptStage contract (program run.p) (program out.p) :=
  ProductionOptStage.ofOptInline ran program targetLowered
    (StageBoundary.ofCorePrograms sourceLowered targetLowered hAtoms hSigs hExports)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs =>
      (links runtime valid linked call process validCall ht hs).1)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, _, entry, stepProgress⟩ :=
        (links runtime valid linked call process validCall ht hs).2
      exact infinite_refines_of_paired_stutter entry stepProgress)

/-- Closed `opt.opt_inline_tco` stage constructor. -/
theorem ProductionOptStage.ofOptInlineTcoClosed {contract : ProgramPassContract}
    {run out : opt.OptRun} (ran : opt.opt_inline_tco run = ok out)
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (sourceLowered : CoreToFullSsa.program run.p external = some (program run.p))
    (targetLowered : CoreToFullSsa.program out.p external = some (program out.p))
    (hAtoms : out.p.atom_table = run.p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink out.p).funs =
      funSignatures (CoreToFullSsa.programLink run.p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program out.p)).isSome = (call.entry (program run.p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program run.p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program run.p) →
        call.entry (program out.p) = some t →
        call.entry (program run.p) = some s →
        (∃ initial : ssa.SsaProgram → State World,
          initial run.p = State.initial s process call.args ∧
          initial out.p = State.initial t process call.args ∧
          (∀ {before after}, opt.opt_inline before = ok after →
            Pipeline.Between runtime program initial before.p after.p) ∧
          (∀ {p q facts next index n}, opt.tco.tco p index facts = ok (n, q, next) →
            Pipeline.Between runtime program initial p q) ∧
          (∀ {p f g i facts next n}, p.functions.val[i.val]? = some f →
            opt.bsm.hoist_starts f facts i = ok (n, g, next) →
            Pipeline.Between runtime program initial p (Pipeline.replaceFunction p i g)) ∧
          Pipeline.CleanupLink runtime program initial) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program run.p) (program out.p) related rank
            (State.initial s process call.args) (State.initial t process call.args))) :
    ProductionOptStage contract (program run.p) (program out.p) :=
  ProductionOptStage.ofOptInlineTco ran program targetLowered
    (StageBoundary.ofCorePrograms sourceLowered targetLowered hAtoms hSigs hExports)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs =>
      (links runtime valid linked call process validCall ht hs).1)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, _, entry, stepProgress⟩ :=
        (links runtime valid linked call process validCall ht hs).2
      exact infinite_refines_of_paired_stutter entry stepProgress)

/-- Closed `opt.opt_sroa_dualabi` stage constructor. -/
theorem ProductionOptStage.ofOptSroaDualAbiClosed {contract : ProgramPassContract}
    {run out : opt.OptRun} {plan : witness.ProgramWitness}
    (ran : opt.opt_sroa_dualabi run plan = ok out)
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (sourceLowered : CoreToFullSsa.program run.p external = some (program run.p))
    (targetLowered : CoreToFullSsa.program out.p external = some (program out.p))
    (hAtoms : out.p.atom_table = run.p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink out.p).funs =
      funSignatures (CoreToFullSsa.programLink run.p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program out.p)).isSome = (call.entry (program run.p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program run.p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program run.p) →
        call.entry (program out.p) = some t →
        call.entry (program run.p) = some s →
        (∃ initial : ssa.SsaProgram → State World,
          initial run.p = State.initial s process call.args ∧
          initial out.p = State.initial t process call.args ∧
          (∀ {before after fi arity} (edit : Sroa.AppliedOne before after fi arity),
            Nonempty (Sroa.ApplicationLink runtime (program before) (program after)
              (initial before) (initial after) edit)) ∧
          (∀ {before after known w wid}, opt.dualabi.valid before known w = ok true →
            DualAbi.Specialized before after (UScalar.cast .Usize w.func) wid
              w.param_types.deref w.ret_types.deref →
            Nonempty (DualAbi.Linked runtime (program before) (program after)
              (initial before) (initial after)))) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program run.p) (program out.p) related rank
            (State.initial s process call.args) (State.initial t process call.args))) :
    ProductionOptStage contract (program run.p) (program out.p) :=
  ProductionOptStage.ofOptSroaDualAbi ran program targetLowered
    (StageBoundary.ofCorePrograms sourceLowered targetLowered hAtoms hSigs hExports)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs =>
      (links runtime valid linked call process validCall ht hs).1)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, _, entry, stepProgress⟩ :=
        (links runtime valid linked call process validCall ht hs).2
      exact infinite_refines_of_paired_stutter entry stepProgress)

/-- Closed `opt.opt_end_round_skipping` stage constructor. -/
theorem ProductionOptStage.ofOptEndRoundSkippingClosed {contract : ProgramPassContract}
    {run out : opt.OptRun} {round : U32} {keep : opt.util.BitSet}
    {selected : alloc.vec.Vec Usize}
    (ran : opt.opt_end_round_skipping run round keep = ok (selected, out))
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (sourceLowered : CoreToFullSsa.program run.p external = some (program run.p))
    (targetLowered : CoreToFullSsa.program out.p external = some (program out.p))
    (hAtoms : out.p.atom_table = run.p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink out.p).funs =
      funSignatures (CoreToFullSsa.programLink run.p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program out.p)).isSome = (call.entry (program run.p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program run.p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program run.p) →
        call.entry (program out.p) = some t →
        call.entry (program run.p) = some s →
        (∃ initial : ssa.SsaProgram → State World,
          initial run.p = State.initial s process call.args ∧
          initial out.p = State.initial t process call.args ∧
          (∀ {p q : ssa.SsaProgram} {caller spec boxed},
            DualAbi.CallerSequence caller spec boxed p.functions q.functions →
            Nonempty (DualAbi.Linked runtime (program p) (program q) (initial p) (initial q))) ∧
          (∀ {p q worker result}, Specret.Production p q worker result →
            ∃ related : State World → State World → Prop,
              related (initial p) (initial q) ∧
              ∀ actual : Specret.Production p q worker result, ∀ u v,
                ProgramSimulation.PairedReachable (FullSsa.step runtime (program p))
                  (FullSsa.step runtime (program q)) (initial p) (initial q) u v →
                related u v →
                Specret.Site runtime (program p) (program q) actual related u v)) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program run.p) (program out.p) related rank
            (State.initial s process call.args) (State.initial t process call.args))) :
    ProductionOptStage contract (program run.p) (program out.p) :=
  ProductionOptStage.ofOptEndRoundSkipping ran program targetLowered
    (StageBoundary.ofCorePrograms sourceLowered targetLowered hAtoms hSigs hExports)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs =>
      (links runtime valid linked call process validCall ht hs).1)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, _, entry, stepProgress⟩ :=
        (links runtime valid linked call process validCall ht hs).2
      exact infinite_refines_of_paired_stutter entry stepProgress)

/-- Closed `opt.opt_end_round` stage constructor. -/
theorem ProductionOptStage.ofOptEndRoundClosed {contract : ProgramPassContract}
    {run out : opt.OptRun} {round : U32}
    (ran : opt.opt_end_round run round = ok out)
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (sourceLowered : CoreToFullSsa.program run.p external = some (program run.p))
    (targetLowered : CoreToFullSsa.program out.p external = some (program out.p))
    (hAtoms : out.p.atom_table = run.p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink out.p).funs =
      funSignatures (CoreToFullSsa.programLink run.p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program out.p)).isSome = (call.entry (program run.p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program run.p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program run.p) →
        call.entry (program out.p) = some t →
        call.entry (program run.p) = some s →
        (∃ initial : ssa.SsaProgram → State World,
          initial run.p = State.initial s process call.args ∧
          initial out.p = State.initial t process call.args ∧
          ∀ {keep selected}, opt.util.BitSet.new 0#usize = ok keep →
            opt.opt_end_round_skipping run round keep = ok (selected, out) →
            Pipeline.Between runtime program initial run.p out.p) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program run.p) (program out.p) related rank
            (State.initial s process call.args) (State.initial t process call.args))) :
    ProductionOptStage contract (program run.p) (program out.p) :=
  ProductionOptStage.ofOptEndRound ran program targetLowered
    (StageBoundary.ofCorePrograms sourceLowered targetLowered hAtoms hSigs hExports)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs =>
      (links runtime valid linked call process validCall ht hs).1)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, _, entry, stepProgress⟩ :=
        (links runtime valid linked call process validCall ht hs).2
      exact infinite_refines_of_paired_stutter entry stepProgress)

/-- Closed `opt.scalar_pre` stage constructor. -/
theorem ProductionOptStage.ofScalarPreClosed {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {i : Usize} {st stats : opt.OptStats}
    (ran : opt.scalar_pre p facts i st = ok (q, next, stats))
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
          (∀ {p q facts next n}, opt.fold.canon_cmps p i facts = ok (n, q, next) →
            Pipeline.Between runtime program initial p q) ∧
          (∀ {p q facts next}, opt.fold.fold_function p i facts false = ok (q, next) →
            Pipeline.Between runtime program initial p q) ∧
          (∀ {p q facts next n}, opt.sroa.sroa_phis p i facts = ok (n, q, next) →
            Pipeline.Between runtime program initial p q) ∧
          (∀ {p q facts next n}, opt.unbox.unbox p i facts = ok (n, q, next) →
            Pipeline.Between runtime program initial p q) ∧
          Pipeline.CleanupLink runtime program initial) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args))) :
    ProductionOptStage contract (program p) (program q) :=
  ProductionOptStage.ofScalarPre ran program targetLowered
    (StageBoundary.ofCorePrograms sourceLowered targetLowered hAtoms hSigs hExports)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs =>
      (links runtime valid linked call process validCall ht hs).1)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, _, entry, stepProgress⟩ :=
        (links runtime valid linked call process validCall ht hs).2
      exact infinite_refines_of_paired_stutter entry stepProgress)

/-- Closed `opt.scalar_spec` stage constructor. -/
theorem ProductionOptStage.ofScalarSpecClosed {contract : ProgramPassContract}
    {run out : opt.OptRun} {i : Usize}
    (ran : opt.scalar_spec run i = ok out)
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (sourceLowered : CoreToFullSsa.program run.p external = some (program run.p))
    (targetLowered : CoreToFullSsa.program out.p external = some (program out.p))
    (hAtoms : out.p.atom_table = run.p.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink out.p).funs =
      funSignatures (CoreToFullSsa.programLink run.p).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program out.p)).isSome = (call.entry (program run.p)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program run.p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program run.p) →
        call.entry (program out.p) = some t →
        call.entry (program run.p) = some s →
        (∃ initial : ssa.SsaProgram → State World,
          initial run.p = State.initial s process call.args ∧
          initial out.p = State.initial t process call.args ∧
          (∀ {before prepared header facts next},
            SpecLoop.Preparation before prepared i header facts next →
            Pipeline.Between runtime program initial before prepared) ∧
          (∀ {prepared output header worker body preheader facts next}
            (edit : SpecLoop.Version prepared output i header worker body preheader facts next),
            Nonempty (SpecLoop.Linked runtime (program prepared) (program output)
              (initial prepared) (initial output) edit)) ∧
          Pipeline.CleanupLink runtime program initial) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program run.p) (program out.p) related rank
            (State.initial s process call.args) (State.initial t process call.args))) :
    ProductionOptStage contract (program run.p) (program out.p) :=
  ProductionOptStage.ofScalarSpec ran program targetLowered
    (StageBoundary.ofCorePrograms sourceLowered targetLowered hAtoms hSigs hExports)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs =>
      (links runtime valid linked call process validCall ht hs).1)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, _, entry, stepProgress⟩ :=
        (links runtime valid linked call process validCall ht hs).2
      exact infinite_refines_of_paired_stutter entry stepProgress)

/-- Closed `opt.scalar_post` stage constructor. -/
theorem ProductionOptStage.ofScalarPostClosed {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {i : Usize} {st stats : opt.OptStats}
    (ran : opt.scalar_post p facts i st = ok (q, next, stats))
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
          (∀ {p q facts next}, opt.fold.peephole p i facts = ok (q, next) →
            Pipeline.Between runtime program initial p q) ∧
          (∀ {p q n}, opt.gvn.gvn p i = ok (n, q) →
            Pipeline.Between runtime program initial p q) ∧
          (∀ {p q facts next n}, opt.licm.licm p i facts = ok (n, q, next) →
            Pipeline.Between runtime program initial p q) ∧
          (∀ {p f g n}, p.functions.val[i.val]? = some f →
            opt.sink.sink_boxes f = ok (n, g) →
            Pipeline.Between runtime program initial p (Pipeline.replaceFunction p i g)) ∧
          Pipeline.CleanupLink runtime program initial) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program p) (program q) related rank
            (State.initial s process call.args) (State.initial t process call.args))) :
    ProductionOptStage contract (program p) (program q) :=
  ProductionOptStage.ofScalarPost ran program targetLowered
    (StageBoundary.ofCorePrograms sourceLowered targetLowered hAtoms hSigs hExports)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs =>
      (links runtime valid linked call process validCall ht hs).1)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, _, entry, stepProgress⟩ :=
        (links runtime valid linked call process validCall ht hs).2
      exact infinite_refines_of_paired_stutter entry stepProgress)

/-- Closed `opt.finish_one` per-function epilogue stage constructor. -/
theorem ProductionOptStage.ofFinishOneClosed {contract : ProgramPassContract}
    {input output : ssa.SsaFunction} (ran : opt.finish_one input = ok output)
    (program : ssa.SsaFunction → FullSsa.Program)
    {sourceCore targetCore : ssa.SsaProgram} {external : Exports}
    (sourceLowered : CoreToFullSsa.program sourceCore external = some (program input))
    (targetLowered : CoreToFullSsa.program targetCore external = some (program output))
    (hAtoms : targetCore.atom_table = sourceCore.atom_table)
    (hSigs : funSignatures (CoreToFullSsa.programLink targetCore).funs =
      funSignatures (CoreToFullSsa.programLink sourceCore).funs)
    (hExports : ∀ call : ExportedCall,
      (call.entry (program output)).isSome = (call.entry (program input)).isSome)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program input).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program input) →
        call.entry (program output) = some t →
        call.entry (program input) = some s →
        (∃ initial : ssa.SsaFunction → State World,
          initial input = State.initial s process call.args ∧
          initial output = State.initial t process call.args ∧
          (∀ {f g}, opt.rewrite.cleanup f = ok g →
            ForwardRewrite.Refines runtime (program f) (program g) (initial f) (initial g)) ∧
          (∀ {f g forwarded unrolled n u r},
            ForwardRewrite.Forwarding f forwarded n →
            opt.spec.unroll_counted forwarded = ok (u, unrolled) →
            opt.rewrite.remat_consts unrolled = ok (r, g) →
            ForwardRewrite.Refines runtime (program f) (program forwarded) (initial f) (initial forwarded) ∧
            ForwardRewrite.Refines runtime (program forwarded) (program unrolled)
              (initial forwarded) (initial unrolled) ∧
            ForwardRewrite.Refines runtime (program unrolled) (program g) (initial unrolled) (initial g))) ∧
        (∃ (related : State World → State World → Prop) (rank : State World → State World → Nat),
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (program input) (program output) related rank
            (State.initial s process call.args) (State.initial t process call.args))) :
    ProductionOptStage contract (program input) (program output) :=
  ProductionOptStage.ofFinishOne ran program targetLowered
    (StageBoundary.ofCorePrograms sourceLowered targetLowered hAtoms hSigs hExports)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs =>
      (links runtime valid linked call process validCall ht hs).1)
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨_, _, entry, stepProgress⟩ :=
        (links runtime valid linked call process validCall ht hs).2
      exact infinite_refines_of_paired_stutter entry stepProgress)

/-! ## Section 2: Unified `ProductionOptDriverSequence` & 1-Step Top-Level `optimize_program` Dual-ISA Theorems -/

/-- Complete stage-by-stage trace of the top-level `optimize_program_with_stats`
production driver (`opt_begin` → `opt_fold` → `opt_inline_tco` → `opt_sroa_dualabi`
→ `opt_prepare_rounds` → scalar rounds → `finish_one` loop → `opt_finish_flags`
→ `opt_result`).

Zero-obligation stages (`opt_prepare_rounds`, `opt_finish_flags`, and `opt_result`
fallback cloning) are discharged automatically inside `toPipeline`. -/
structure ProductionOptDriverSequence (contract : ProgramPassContract)
    (external : Exports) (original output : ssa.SsaProgram)
    (originalSsa outputSsa : FullSsa.Program) where
  plan : witness.ProgramWitness
  valid : Bool
  stats : opt.OptStats
  afterBegin : opt.OptRun
  afterFold : opt.OptRun
  afterInlineTco : opt.OptRun
  afterSroaDualAbi : opt.OptRun
  afterPrepare : opt.OptRun
  afterRounds : opt.OptRun
  afterFinishOne : opt.OptRun
  afterFinishFlags : opt.OptRun
  beginSsa : FullSsa.Program
  foldSsa : FullSsa.Program
  inlineTcoSsa : FullSsa.Program
  sroaDualAbiSsa : FullSsa.Program
  prepareSsa : FullSsa.Program
  roundsSsa : FullSsa.Program
  finishOneSsa : FullSsa.Program
  finishFlagsSsa : FullSsa.Program
  originalCode : CoreToFullSsa.program original external = some originalSsa
  beginCode : CoreToFullSsa.program afterBegin.p external = some beginSsa
  foldCode : CoreToFullSsa.program afterFold.p external = some foldSsa
  inlineTcoCode : CoreToFullSsa.program afterInlineTco.p external = some inlineTcoSsa
  sroaDualAbiCode : CoreToFullSsa.program afterSroaDualAbi.p external = some sroaDualAbiSsa
  prepareCode : CoreToFullSsa.program afterPrepare.p external = some prepareSsa
  roundsCode : CoreToFullSsa.program afterRounds.p external = some roundsSsa
  finishOneCode : CoreToFullSsa.program afterFinishOne.p external = some finishOneSsa
  finishFlagsCode : CoreToFullSsa.program afterFinishFlags.p external = some finishFlagsSsa
  outputCode : CoreToFullSsa.program output external = some outputSsa
  foldRan : opt.opt_fold afterBegin = ok afterFold
  inlineTcoRan : opt.opt_inline_tco afterFold = ok afterInlineTco
  sroaDualAbiRan : opt.opt_sroa_dualabi afterInlineTco plan = ok afterSroaDualAbi
  prepareRan : opt.opt_prepare_rounds afterSroaDualAbi = ok afterPrepare
  finishFlagsRan : opt.opt_finish_flags afterFinishOne plan = ok afterFinishFlags
  resultRan : opt.opt_result afterFinishFlags original valid = ok (output, stats)
  beginPipeline : ProductionPipeline contract originalSsa beginSsa
  foldStage : ProductionOptStage contract beginSsa foldSsa
  inlineTcoStage : ProductionOptStage contract foldSsa inlineTcoSsa
  sroaDualAbiStage : ProductionOptStage contract inlineTcoSsa sroaDualAbiSsa
  roundsPipeline : ProductionPipeline contract prepareSsa roundsSsa
  finishOnePipeline : ProductionPipeline contract roundsSsa finishOneSsa

/-- Compose an entire `ProductionOptDriverSequence` into a single
`ProductionPipeline`, automatically discharging `opt_prepare_rounds`,
`opt_finish_flags`, and all three paths of `opt_result`. -/
theorem ProductionOptDriverSequence.toPipeline {contract : ProgramPassContract}
    {external : Exports} {original output : ssa.SsaProgram}
    {originalSsa outputSsa : FullSsa.Program}
    (seq : ProductionOptDriverSequence contract external original output originalSsa outputSsa) :
    ProductionPipeline contract originalSsa outputSsa :=
  ProductionPipeline.ofOptResult seq.resultRan seq.originalCode seq.finishFlagsCode seq.outputCode
    (fun _ =>
      seq.beginPipeline.append
        (ProductionPipeline.cons seq.foldStage
          (ProductionPipeline.cons seq.inlineTcoStage
            (ProductionPipeline.cons seq.sroaDualAbiStage
              (ProductionPipeline.cons
                (ProductionOptStage.ofOptPrepareRounds contract seq.prepareRan
                  seq.sroaDualAbiCode seq.prepareCode)
                (seq.roundsPipeline.append
                  (seq.finishOnePipeline.append
                    (ProductionPipeline.cons
                      (ProductionOptStage.ofOptFinishFlags contract seq.finishFlagsRan
                        seq.finishOneCode seq.finishFlagsCode)
                      (ProductionPipeline.nil _)))))))))

/-- 1-step end-to-end AArch64 master theorem for a complete
`ProductionOptDriverSequence`, ready for immediate Wave 3.8e `optimize_program`
plug-in with active `x27` preemption bound. -/
theorem beam_bytes_after_full_opt_driver_to_a64_charging {contract : ProgramPassContract}
    {external : Exports} {original output : ssa.SsaProgram}
    {source originalSsa outputSsa finalTarget : FullSsa.Program}
    (prePipeline : ProductionPipeline contract source originalSsa)
    (driverSeq : ProductionOptDriverSequence contract external original output originalSsa outputSsa)
    (postPipeline : ProductionPipeline contract outputSsa finalTarget)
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
    (prePipeline.append (driverSeq.toPipeline.append postPipeline))
    passes link bytes runtime validRuntime beamModule decoded supported decodedSource
    e0 ops labels safepoints pb hf hl hbuf hsize abi costs layout call process
    linked validCall entry machSel m0 hm0Pc hm0Ov hm0Rep matchGroup matchStop abiReturn abiExit

/-- 1-step end-to-end x86-64 master theorem for a complete
`ProductionOptDriverSequence`, ready for immediate Wave 3.8e `optimize_program`
plug-in with active `r14` preemption bound. -/
theorem beam_bytes_after_full_opt_driver_to_x86_charging {contract : ProgramPassContract}
    {external : Exports} {original output : ssa.SsaProgram}
    {source originalSsa outputSsa finalTarget : FullSsa.Program}
    (prePipeline : ProductionPipeline contract source originalSsa)
    (driverSeq : ProductionOptDriverSequence contract external original output originalSsa outputSsa)
    (postPipeline : ProductionPipeline contract outputSsa finalTarget)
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
    (prePipeline.append (driverSeq.toPipeline.append postPipeline))
    passes link bytes runtime validRuntime beamModule decoded supported decodedSource
    e0 ops labels safepoints pb hf hl hbuf hsize abi costs layout call process
    linked validCall entry machSel m0 hm0Ov hm0Rep matchGroup matchStop abiReturn abiExit

/-! ## Section 3: Concrete 148-byte Arithmetic `.beam` + Real `opt.fold_one` Constant Folding Dual-ISA Witnesses -/

/-- Concrete 148-byte `.beam` module exporting `arith:sum/2`, whose bytecode
executes `gc_bif2 {f, 0} 2 (ImpT[0] = erlang:'+'/2) {integer, 15} {integer, 12} {x, 0}; return`.
Decoded directly inside Lean by real Aeneas-extracted `beam.decode_module` with
zero decode hypotheses. -/
def arithConstBytes : Slice U8 :=
  Slice.from [
    0x46#u8, 0x4F#u8, 0x52#u8, 0x31#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x8C#u8, 0x42#u8, 0x45#u8, 0x41#u8, 0x4D#u8,
    0x41#u8, 0x74#u8, 0x55#u8, 0x38#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x17#u8, 0xFF#u8, 0xFF#u8, 0xFF#u8, 0xFC#u8,
    0x50#u8, 0x61#u8, 0x72#u8, 0x69#u8, 0x74#u8, 0x68#u8, 0x30#u8, 0x73#u8, 0x75#u8, 0x6D#u8, 0x60#u8, 0x65#u8,
    0x72#u8, 0x6C#u8, 0x61#u8, 0x6E#u8, 0x67#u8, 0x10#u8, 0x2B#u8, 0x00#u8, 0x43#u8, 0x6F#u8, 0x64#u8, 0x65#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x25#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0xBF#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,
    0x01#u8, 0x10#u8, 0x02#u8, 0x12#u8, 0x22#u8, 0x20#u8, 0x01#u8, 0x20#u8, 0x7D#u8, 0x05#u8, 0x20#u8, 0x00#u8,
    0xF1#u8, 0xC1#u8, 0x03#u8, 0x13#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x53#u8, 0x74#u8, 0x72#u8, 0x54#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x49#u8, 0x6D#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x45#u8, 0x78#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8] (by scalar_tac)

/-- Concrete `BeamcCore` SSA function before `opt.fold_one`:
computes `v2 = ConstSmall 15; v3 = ConstSmall 12; v4 = Add v2 v3 none; Return [v4]`. -/
def arithFoldBeforeFn : ssa.SsaFunction :=
  { id := 0#u32
    mod_atom := 25#u32
    fun_atom := 26#u32
    arity := 2#u16
    conv := .Boxed
    param_types := alloc.vec.Vec.from [.Term, .Term] (by scalar_tac)
    ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32, 1#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .ConstSmall 2#u32 15#i64,
              .ConstSmall 3#u32 12#i64,
              .Add 4#u32 2#u32 3#u32 none ] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [4#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term, .Term, .Term, .Term] (by scalar_tac) }

/-- Concrete `BeamcCore` SSA function after real `opt.fold_one` (`fold_function` + `cleanup`):
`Add 4 2 3 none` is constant-folded to `ConstSmall 4 27#i64` and dead `ConstSmall 2`/`3`
are eliminated by `cleanup`. -/
def arithFoldAfterFn : ssa.SsaFunction :=
  { arithFoldBeforeFn with
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32, 1#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .ConstSmall 4#u32 27#i64 ] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [4#u32] (by scalar_tac)) } ] (by scalar_tac) }

def arithAtomTable : alloc.vec.Vec String :=
  alloc.vec.Vec.from
    ["false", "true", "ok", "error", "undefined", "badarg", "badarith",
     "badmatch", "function_clause", "case_clause", "if_clause", "undef", "badarity",
     "badfun", "badmap", "badkey", "badrecord", "system_limit", "normal", "kill",
     "killed", "exit", "throw", "nil", "dynamic_code_loading_disabled",
     "arith", "sum", "erlang", "+", "load_nif"] (by scalar_tac)

def mkArithCoreProg (fn : ssa.SsaFunction) : ssa.SsaProgram :=
  { functions := alloc.vec.Vec.from [fn] (by scalar_tac)
    atom_table := arithAtomTable
    literals := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _
    exports := alloc.vec.Vec.from [(25#u32, 26#u32, 2#u32, 0#u32)] (by scalar_tac)
    on_load := alloc.vec.Vec.new _ }

def arithFoldBeforeProg : ssa.SsaProgram := mkArithCoreProg arithFoldBeforeFn
def arithFoldAfterProg : ssa.SsaProgram := mkArithCoreProg arithFoldAfterFn

def arithFoldInitFacts : opt.facts.Facts :=
  { vals := alloc.vec.Vec.from
      [alloc.vec.Vec.from [.Any, .Any, .Any, .Any, .Any] (by scalar_tac)] (by scalar_tac)
    rets := alloc.vec.Vec.from
      [alloc.vec.Vec.from [.Any] (by scalar_tac)] (by scalar_tac)
    exec := alloc.vec.Vec.from
      [{ words := alloc.vec.Vec.from [1#u64] (by scalar_tac) }] (by scalar_tac)
    accepted := emptyBitSet }

section ArithFoldEval

set_option maxHeartbeats 40000000
set_option cbv.maxSteps 600000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail

open Lean Meta in
local cbv_simproc ↓ resolveArithFoldBits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc ↓ resolveArithFoldBitsProj ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

attribute [local cbv_opaque] System.Platform.numBits U32.max Usize.max Slice.clone

private def arithCloneList {T : Type} (c : T → Result T) : List T → Result (List T)
  | [] => ok []
  | a :: xs =>
    Aeneas.Std.bind (arithCloneList c xs) (fun xs' =>
      Aeneas.Std.bind (c a) (fun a' => ok (a' :: xs')))

private theorem arithCloneList_eq_mapM_with_length {T : Type} (c : T → Result T) (l : List T) :
    arithCloneList c l = Aeneas.Std.bind (List.mapM_with_length c l) (fun l' => ok l'.val) := by
  have hpure : ∀ {α : Type} (x : α), (pure x : Result α) = ok x := fun _ => rfl
  induction l with
  | nil => simp [arithCloneList, List.mapM_with_length, hpure, Aeneas.Std.bind_ok]
  | cons a xs ih =>
    simp only [arithCloneList, List.mapM_with_length, ih, bind_tc_eq, hpure, Aeneas.Std.bind_assoc,
      Aeneas.Std.bind_ok]

@[local cbv_eval] private theorem arithSliceClone {T : Type} (c : T → Result T) (s : Slice T) :
    Slice.clone c s =
      Aeneas.Std.bind (arithCloneList c s.val) (fun l' =>
        if h : l'.length ≤ Usize.max then ok (Slice.from l' h) else fail .panic) := by
  unfold Slice.clone List.clone
  rw [bind_tc_eq, arithCloneList_eq_mapM_with_length, Aeneas.Std.bind_assoc]
  congr 1; funext l'
  have hlen : l'.val.length ≤ Usize.max := by rw [l'.property]; exact s.property
  simp [Aeneas.Std.bind_ok, hlen]
@[local cbv_eval] private theorem arithFoldPureEq {α : Type} (x : α) :
    (pure x : Result α) = ok x := rfl
@[local cbv_eval] private theorem arithFoldBindTcEq {α β : Type} (x : Result α) (f : α → Result β) :
    (x >>= f) = Aeneas.Std.bind x f := rfl
@[local cbv_eval] private theorem arithFoldMonadBindOk {α β : Type} (x : α) (f : α → Result β) :
    (@Bind.bind Result Monad.toBind α β (ok x) f) = f x := Aeneas.Std.bind_ok x f
@[local cbv_eval] private theorem arithFoldUsizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem arithFoldU32Max : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem arithFoldScalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[local cbv_eval] private theorem arithFoldScalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[local cbv_eval] private theorem arithFoldIntMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[local cbv_eval] private theorem arithFoldIntMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]
attribute [local cbv_opaque] Aeneas.Std.Option.ofResult
@[local cbv_eval] private theorem arithFoldOptionOfResultOk {α : Type} (x : α) :
    Aeneas.Std.Option.ofResult (ok x) = some x := by
  simp [Aeneas.Std.Option.ofResult]
@[local cbv_eval] private theorem arithFoldOptionOfResultFail {α : Type} (e : Error) :
    Aeneas.Std.Option.ofResult (Result.fail e : Result α) = none := by
  simp [Aeneas.Std.Option.ofResult]

def arithFoldAfterFacts : opt.facts.Facts :=
  { arithFoldInitFacts with
    vals := alloc.vec.Vec.from
      [alloc.vec.Vec.from
        [.Any, .Any, .SmallInt 15#i64 15#i64, .SmallInt 12#i64 12#i64, .SmallInt 27#i64 27#i64]
        (by scalar_tac)] (by scalar_tac) }

/-- Real Aeneas-extracted `opt.fold_one` (`opt.fold.fold_function` + `opt.rewrite.cleanup`)
evaluated inside Lean via `cbv`: folds `ConstSmall 15 + ConstSmall 12` into
`ConstSmall 27` and eliminates the dead operand definitions. -/
theorem arithFold_eval :
    opt.fold_one arithFoldBeforeProg arithFoldInitFacts 0#usize =
      ok (arithFoldAfterProg, arithFoldAfterFacts) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end ArithFoldEval

/-- Non-identity proof: `opt.fold_one` (`fold_function` + `cleanup`) strictly
changed the SSA program (`arithFoldAfterProg ≠ arithFoldBeforeProg`). -/
theorem arithFoldAfterProg_ne_before : arithFoldAfterProg ≠ arithFoldBeforeProg := by
  intro h
  have hlen :
      (arithFoldAfterProg.functions.val.map fun f => f.blocks.val.map fun b => b.instrs.val.length) =
      (arithFoldBeforeProg.functions.val.map fun f => f.blocks.val.map fun b => b.instrs.val.length) :=
    congrArg (fun p => p.functions.val.map fun f => f.blocks.val.map fun b => b.instrs.val.length) h
  simp [arithFoldAfterProg, arithFoldBeforeProg, mkArithCoreProg,
    arithFoldAfterFn, arithFoldBeforeFn] at hlen

section ArithDecodeEval

set_option maxHeartbeats 40000000
set_option cbv.maxSteps 600000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail
attribute [local cbv_opaque] Slice.from
attribute [local cbv_eval] Slice.from_val

open Lean Meta in
local cbv_simproc ↓ resolveArithDecodeBits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc ↓ resolveArithDecodeBitsProj ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

attribute [local cbv_opaque] System.Platform.numBits U32.max Usize.max

@[local cbv_eval] private theorem arithDecodePureEq {α : Type} (x : α) :
    (pure x : Result α) = ok x := rfl
@[local cbv_eval] private theorem arithDecodeUsizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem arithDecodeU32Max : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem arithDecodeScalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[local cbv_eval] private theorem arithDecodeScalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[local cbv_eval] private theorem arithDecodeIntMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[local cbv_eval] private theorem arithDecodeIntMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]

/-- Concrete decoded `BeamModule` for `arithConstBytes` (`arith:sum/2`,
`gc_bif2 {f, 0} 2 (ImpT[0] = erlang:'+'/2) {integer, 15} {integer, 12} {x, 0}; return`). -/
def arithConstBeamModule : beam.BeamModule :=
  { «name» := "arith"
    atoms := alloc.vec.Vec.from ["arith", "sum", "erlang", "+"] (by scalar_tac)
    exports := alloc.vec.Vec.from [⟨1#u32, 2#u32, 2#u32⟩] (by scalar_tac)
    imports := alloc.vec.Vec.from [⟨2#u32, 3#u32, 2#u32⟩] (by scalar_tac)
    funs := alloc.vec.Vec.new _
    literals := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _
    lines := alloc.vec.Vec.from [⟨0#u32, 0#u32⟩] (by scalar_tac)
    type_chunk := alloc.vec.Vec.new _
    code := alloc.vec.Vec.from
      [⟨1#u16, alloc.vec.Vec.from [.Unsigned 1#u64] (by scalar_tac)⟩,
       ⟨2#u16, alloc.vec.Vec.from [.Atom 0#u32, .Atom 1#u32, .Unsigned 2#u64] (by scalar_tac)⟩,
       ⟨1#u16, alloc.vec.Vec.from [.Unsigned 2#u64] (by scalar_tac)⟩,
       ⟨125#u16, alloc.vec.Vec.from
         [.Label 0#u32, .Unsigned 2#u64, .Unsigned 0#u64, .LiteralInt 15#i64, .LiteralInt 12#i64, .XReg 0#u32]
         (by scalar_tac)⟩,
       ⟨19#u16, alloc.vec.Vec.new _⟩,
       ⟨3#u16, alloc.vec.Vec.new _⟩] (by scalar_tac)
    max_opcode := 191#u32
    label_count := 3#u32
    function_count := 1#u32
    locals := alloc.vec.Vec.new _
    strings := alloc.vec.Vec.new _
    line_files := alloc.vec.Vec.from ["arith.erl"] (by scalar_tac)
    meta_chunk := alloc.vec.Vec.new _
    attr_chunk := alloc.vec.Vec.new _
    cinf_chunk := alloc.vec.Vec.new _
    on_load := none
    nifs := alloc.vec.Vec.new _
    code_format := 0#u32 }

/-- Real Aeneas-extracted `beam.decode_module` evaluated inside Lean via `cbv` on
the concrete 148-byte `arithConstBytes` (zero decode hypotheses). -/
theorem arithConstBytes_decode :
    beam.decode_module arithConstBytes = ok (.Ok arithConstBeamModule) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end ArithDecodeEval

/-! ### Concrete end-to-end dual-ISA witnesses on `arithConstBytes` + `opt.fold_one` + `arithMachOps` -/

def arithConstLinkage : Linkage where
  names := ["false", "true", "ok", "error", "undefined", "badarg", "badarith",
    "badmatch", "function_clause", "case_clause", "if_clause", "undef", "badarity",
    "badfun", "badmap", "badkey", "badrecord", "system_limit", "normal", "kill",
    "killed", "exit", "throw", "nil", "dynamic_code_loading_disabled",
    "arith", "sum", "erlang", "+", "load_nif"]
  builtin := fun _ _ _ => false

def arithConstRuntime : Runtime Unit where
  atoms := ⟨27, 29⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  invokeBif := fun world _ => (.raised ⟨.error, .atom atomUndef, .nil⟩, world)
  send := fun world _ _ msg => (.returned msg, world)
  wait := fun world _ _ => (.blocked, world)

private def arithLayout : Sim.SsaToMach.FullTrace.Placement where
  place _ n := .gpr n
  slot _ l := match l with | .gpr n => some n | _ => none
  recover _ _ := rfl

private def arithSingleReturnAbi {S : Type} (done : S → Prop) : EventABI S Unit :=
  { definingModule := fun _ => 25
    bifAt := fun _ => none
    resumeBif := fun _ _ _ => False
    gcAt := fun _ _ _ => False
    exitAt := fun _ _ => False
    returnAt := fun s v => done s ∧ v = .int 27
    otherEvent := fun _ _ _ _ _ => False }

def arithCall : ExportedCall := ⟨25, 26, [.int 20, .int 22]⟩
def arithProcess : Process Unit := ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩

def arithConstFullBeam : FullBeam.Program :=
  (projectModule arithConstLinkage arithConstBeamModule []).get (by rfl)

theorem arithConstBeamModule_representable :
    DecodedModuleRefines arithConstLinkage arithConstBeamModule arithConstFullBeam := by
  unfold DecodedModuleRefines moduleToFullBeam literalValues
  have hproj : projectModule arithConstLinkage arithConstBeamModule [] =
      some arithConstFullBeam := rfl
  change (ok ([] : List (Option FullVal)) >>= fun literals =>
    ok (projectModule arithConstLinkage arithConstBeamModule literals)) =
      ok (some arithConstFullBeam)
  simp only [bind_tc_eq, Aeneas.Std.bind_ok, hproj]

def arithConstFullSsa : FullSsa.Program :=
  compile arithConstFullBeam

theorem arithConstBytes_decodeToFullSsa :
    decodeToFullSsa arithConstLinkage arithConstBytes = ok (.Ok (some arithConstFullSsa)) := by
  have hmod : moduleToFullBeam arithConstLinkage arithConstBeamModule =
      ok (some arithConstFullBeam) := arithConstBeamModule_representable
  unfold decodeToFullSsa decodeToFullBeam
  simp only [arithConstBytes_decode, hmod, Aeneas.Std.bind_ok]
  rfl

def arithFoldBeforeFullSsa : FullSsa.Program :=
  (CoreToFullSsa.program arithFoldBeforeProg (fun _ _ _ => .undefined)).get (by rfl)

theorem arithFoldBefore_lower :
    CoreToFullSsa.program arithFoldBeforeProg (fun _ _ _ => .undefined) =
      some arithFoldBeforeFullSsa := (Option.some_get _).symm

def arithFoldAfterFullSsa : FullSsa.Program :=
  (CoreToFullSsa.program arithFoldAfterProg (fun _ _ _ => .undefined)).get (by rfl)

theorem arithFoldAfter_lower :
    CoreToFullSsa.program arithFoldAfterProg (fun _ _ _ => .undefined) =
      some arithFoldAfterFullSsa := (Option.some_get _).symm

private theorem arithConstFullSsa_exports_eq :
    arithConstFullSsa.exports = fun m n a =>
      if m = 25 ∧ n = 26 ∧ a = 2 then .function 2 else .undefined := by
  funext m n a
  by_cases hm : m = 25 <;> by_cases hn : n = 26 <;> by_cases ha : a = 2
  · subst hm; subst hn; subst ha; rfl
  all_goals
    change (if m = 25 then
      match #[((26, 2), 2)].findSome? (fun (key, pc) =>
        if key = (n, a) then some pc else none) with
      | some pc => Export.function pc
      | none => Export.undefined
    else Export.undefined) = _
    simp [hm, hn, ha]

private theorem arithConstFullSsa_funs_eq :
    arithConstFullSsa.funs = fun _ _ => none := by
  funext m i
  by_cases hm : m = 25
  · subst hm; rfl
  · change (if m = 25 then [].lookup i else none) = none
    simp [hm]

private theorem arithFoldBeforeFullSsa_exports_eq :
    arithFoldBeforeFullSsa.exports = fun m n a =>
      if m = 25 ∧ n = 26 ∧ a = 2 then .function 0 else .undefined := by
  funext m n a
  by_cases hm : m = 25 <;> by_cases hn : n = 26 <;> by_cases ha : a = 2
  · subst hm; subst hn; subst ha; rfl
  all_goals
    change (match [(25#u32, 26#u32, 2#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = _
    simp [hm, hn, ha]

private theorem arithFoldAfterFullSsa_exports_eq :
    arithFoldAfterFullSsa.exports = fun m n a =>
      if m = 25 ∧ n = 26 ∧ a = 2 then .function 0 else .undefined := by
  funext m n a
  by_cases hm : m = 25 <;> by_cases hn : n = 26 <;> by_cases ha : a = 2
  · subst hm; subst hn; subst ha; rfl
  all_goals
    change (match [(25#u32, 26#u32, 2#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = _
    simp [hm, hn, ha]

private theorem arithFoldBeforeFullSsa_funs_eq :
    arithFoldBeforeFullSsa.funs = fun _ _ => none := by
  funext m i
  cases i with
  | zero =>
    by_cases hm : m = 25
    · subst hm; rfl
    · change (do
        let f ← [arithFoldBeforeFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [arithFoldBeforeFn, hm]
  | succ _ => rfl

private theorem arithFoldAfterFullSsa_funs_eq :
    arithFoldAfterFullSsa.funs = fun _ _ => none := by
  funext m i
  cases i with
  | zero =>
    by_cases hm : m = 25
    · subst hm; rfl
    · change (do
        let f ← [arithFoldAfterFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [arithFoldAfterFn, arithFoldBeforeFn, hm]
  | succ _ => rfl

private theorem arithConstFullSsa_terminates {World : Type} (runtime : Runtime World)
    (process : Process World) (args : List FullVal) :
    ∃ s1 s2,
      FullSsa.step runtime arithConstFullSsa (State.initial ⟨25, 2⟩ process args) = .next [] s1 ∧
      FullSsa.step runtime arithConstFullSsa s1 = .next [] s2 ∧
      FullSsa.step runtime arithConstFullSsa s2 = .done [.evReturn (.int 27)] (.returned (.int 27)) := by
  have hb2 : (arithConstFullSsa.blocks 25)[2]? = some (.control (.branch 3)) := by
    cbv
  have hb3 : (arithConstFullSsa.blocks 25)[3]? =
      some (.prim { op := .add, args := [.constant (.int 15), .constant (.int 12)],
                    replacements := [0], failBlock := none }) := by
    cbv
  have hb4 : (arithConstFullSsa.blocks 25)[4]? = some (.control (.ret (.param 1))) := by
    cbv
  let s0 := State.initial ⟨25, 2⟩ process args
  let s1 := s0.atPc 3
  let s2 := (s1.withRegs (s1.frame.regs.write 0 (.int 27))).atPc 4
  refine ⟨s1, s2, ?_, ?_, ?_⟩
  · unfold FullSsa.step
    change (match (arithConstFullSsa.blocks 25)[2]? with
      | none => TracedStep.stuck
      | some b => FullSsa.exec runtime arithConstFullSsa s0 b) = _
    rw [hb2]
    simp [FullSsa.exec, FullSsa.execTerm, jump, s0, s1, State.initial, State.atPc]
  · unfold FullSsa.step
    change (match (arithConstFullSsa.blocks 25)[3]? with
      | none => TracedStep.stuck
      | some b => FullSsa.exec runtime arithConstFullSsa s1 b) = _
    rw [hb3]
    have hadd : Prim.eval runtime 25 process Prim.add [.int 15, .int 12] =
        .values [.int 27] process [] := rfl
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
      s0, s1, s2, State.initial, State.withRegs, State.atPc, hadd, FullSsa.bindResults, State.advance]
  · unfold FullSsa.step
    change (match (arithConstFullSsa.blocks 25)[4]? with
      | none => TracedStep.stuck
      | some b => FullSsa.exec runtime arithConstFullSsa s2 b) = _
    rw [hb4]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read,
      s0, s1, s2, State.initial, State.withRegs, State.atPc, RegFile.write, returnValue, returnValues]

private theorem arithFoldBeforeFullSsa_terminates {World : Type} (runtime : Runtime World)
    (process : Process World) (args : List FullVal) :
    ∃ s1 s2 s3,
      FullSsa.step runtime arithFoldBeforeFullSsa (State.initial ⟨25, 0⟩ process args) = .next [] s1 ∧
      FullSsa.step runtime arithFoldBeforeFullSsa s1 = .next [] s2 ∧
      FullSsa.step runtime arithFoldBeforeFullSsa s2 = .next [] s3 ∧
      FullSsa.step runtime arithFoldBeforeFullSsa s3 = .done [.evReturn (.int 27)] (.returned (.int 27)) := by
  have hb0 : (arithFoldBeforeFullSsa.blocks 25)[0]? =
      some (.prim { op := .move, args := [.constant (.int 15)],
                    replacements := [4], failBlock := none }) := rfl
  have hb1 : (arithFoldBeforeFullSsa.blocks 25)[1]? =
      some (.prim { op := .move, args := [.constant (.int 12)],
                    replacements := [5], failBlock := none }) := rfl
  have hb2 : (arithFoldBeforeFullSsa.blocks 25)[2]? =
      some (.prim { op := .add, args := [.param 5, .param 6],
                    replacements := [6], failBlock := none }) := rfl
  have hb3 : (arithFoldBeforeFullSsa.blocks 25)[3]? =
      some (.control (.retMany [.param 7])) := rfl
  let s0 := State.initial ⟨25, 0⟩ process args
  let s1 := (s0.withRegs (s0.frame.regs.write 4 (.int 15))).atPc 1
  let s2 := (s1.withRegs (s1.frame.regs.write 5 (.int 12))).atPc 2
  let s3 := (s2.withRegs (s2.frame.regs.write 6 (.int 27))).atPc 3
  refine ⟨s1, s2, s3, ?_, ?_, ?_, ?_⟩
  · unfold FullSsa.step
    change (match (arithFoldBeforeFullSsa.blocks 25)[0]? with
      | none => TracedStep.stuck
      | some b => FullSsa.exec runtime arithFoldBeforeFullSsa s0 b) = _
    rw [hb0]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
      FullSsa.bindResults, State.advance, s0, s1, State.initial, State.withRegs, State.atPc]
  · unfold FullSsa.step
    change (match (arithFoldBeforeFullSsa.blocks 25)[1]? with
      | none => TracedStep.stuck
      | some b => FullSsa.exec runtime arithFoldBeforeFullSsa s1 b) = _
    rw [hb1]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
      FullSsa.bindResults, State.advance, s0, s1, s2, State.initial, State.withRegs, State.atPc]
  · unfold FullSsa.step
    change (match (arithFoldBeforeFullSsa.blocks 25)[2]? with
      | none => TracedStep.stuck
      | some b => FullSsa.exec runtime arithFoldBeforeFullSsa s2 b) = _
    rw [hb2]
    have hadd : Prim.eval runtime 25 process Prim.add [.int 15, .int 12] =
        .values [.int 27] process [] := rfl
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
      s0, s1, s2, s3, State.initial, State.withRegs, State.atPc, RegFile.write,
      hadd, FullSsa.bindResults, State.advance]
  · unfold FullSsa.step
    change (match (arithFoldBeforeFullSsa.blocks 25)[3]? with
      | none => TracedStep.stuck
      | some b => FullSsa.exec runtime arithFoldBeforeFullSsa s3 b) = _
    rw [hb3]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read,
      s0, s1, s2, s3, State.initial, State.withRegs, State.atPc, RegFile.write, returnValues]

private theorem arithFoldAfterFullSsa_terminates {World : Type} (runtime : Runtime World)
    (process : Process World) (args : List FullVal) :
    ∃ s1,
      FullSsa.step runtime arithFoldAfterFullSsa (State.initial ⟨25, 0⟩ process args) = .next [] s1 ∧
      FullSsa.step runtime arithFoldAfterFullSsa s1 = .done [.evReturn (.int 27)] (.returned (.int 27)) := by
  have hb0 : (arithFoldAfterFullSsa.blocks 25)[0]? =
      some (.prim { op := .move, args := [.constant (.int 27)],
                    replacements := [6], failBlock := none }) := rfl
  have hb1 : (arithFoldAfterFullSsa.blocks 25)[1]? =
      some (.control (.retMany [.param 7])) := rfl
  let s0 := State.initial ⟨25, 0⟩ process args
  let s1 := (s0.withRegs (s0.frame.regs.write 6 (.int 27))).atPc 1
  refine ⟨s1, ?_, ?_⟩
  · unfold FullSsa.step
    change (match (arithFoldAfterFullSsa.blocks 25)[0]? with
      | none => TracedStep.stuck
      | some b => FullSsa.exec runtime arithFoldAfterFullSsa s0 b) = _
    rw [hb0]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
      FullSsa.bindResults, State.advance, s0, s1, State.initial, State.withRegs, State.atPc]
  · unfold FullSsa.step
    change (match (arithFoldAfterFullSsa.blocks 25)[1]? with
      | none => TracedStep.stuck
      | some b => FullSsa.exec runtime arithFoldAfterFullSsa s1 b) = _
    rw [hb1]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read,
      s0, s1, State.initial, State.withRegs, State.atPc, RegFile.write, returnValues]

/-- Helper: `ForwardRewrite.Refines` when `p` terminates in `kp` steps and `q`
terminates in `kq` steps, both silently returning the same value `x`. -/
private theorem arith_refines_of_quiet_return {World : Type} (runtime : Runtime World)
    {p q : FullSsa.Program} {s t : State World} {x : FullVal} {kp : Nat}
    (hPdone : TracedStep.run (FullSsa.step runtime p) kp s = ([.evReturn x], some (.inl (.returned x))))
    (hQcases : ∀ fuel,
      (∃ u, TracedStep.run (FullSsa.step runtime q) fuel t = ([], some (.inr u))) ∨
      TracedStep.run (FullSsa.step runtime q) fuel t = ([.evReturn x], some (.inl (.returned x)))) :
    ForwardRewrite.Refines runtime p q s t := by
  constructor
  · rintro visible ⟨actual, ⟨fuel, rfl⟩, rfl⟩
    rcases hQcases fuel with ⟨u, h⟩ | h
    · rw [h]; exact ⟨[], ⟨0, rfl⟩, rfl⟩
    · rw [h]; exact ⟨[.evReturn x], ⟨kp, by simpa using congrArg Prod.fst hPdone⟩, rfl⟩
  · intro fuel trace final hfin
    rcases hQcases fuel with ⟨u, h⟩ | h
    · rw [h] at hfin; cases hfin
    · rw [h] at hfin
      injection hfin with htr hf
      injection hf with hfin'
      injection hfin' with hfEq
      subst htr; subst hfEq
      exact ⟨kp, [.evReturn x], hPdone, rfl⟩

/-- Stage 1: bridge decoded `arithConstFullSsa` (`arithConstBytes`) to
`arithFoldBeforeFullSsa` (`arithFoldBeforeProg`). -/
theorem bridgeArithToCoreStage :
    ProductionOptStage (fun _ => True) arithConstFullSsa arithFoldBeforeFullSsa := by
  refine .ofRefines
    { exports := fun call => by
        simp only [ExportedCall.entry, arithConstFullSsa_exports_eq, arithFoldBeforeFullSsa_exports_eq]
        by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 2
        · simp [h]; split <;> rfl
        · simp [h]
      signatures := by
        simp [arithConstFullSsa_funs_eq, arithFoldBeforeFullSsa_funs_eq]
      atoms := rfl }
    (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, arithConstFullSsa_exports_eq] at hs
      simp only [ExportedCall.entry, arithFoldBeforeFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 2
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at hs ht
        by_cases hacc : call.args.all CallRep.term.accepts = true
        · simp only [hacc, ↓reduceIte] at hs ht
          cases hs; cases ht
          obtain ⟨src1, src2, hSrc0, hSrc1, hSrc2⟩ := arithConstFullSsa_terminates runtime process call.args
          obtain ⟨s1, s2, s3, hTgt0, hTgt1, hTgt2, hTgt3⟩ :=
            arithFoldBeforeFullSsa_terminates runtime process call.args
          refine arith_refines_of_quiet_return runtime (x := .int 27) (kp := 3)
            (by simp [TracedStep.run, hSrc0, hSrc1, hSrc2]) ?_
          intro fuel
          cases fuel with
          | zero => exact Or.inl ⟨_, rfl⟩
          | succ n =>
            cases n with
            | zero => exact Or.inl ⟨s1, by simp [TracedStep.run, hTgt0]⟩
            | succ n =>
              cases n with
              | zero => exact Or.inl ⟨s2, by simp [TracedStep.run, hTgt0, hTgt1]⟩
              | succ n =>
                cases n with
                | zero => exact Or.inl ⟨s3, by simp [TracedStep.run, hTgt0, hTgt1, hTgt2]⟩
                | succ _ => exact Or.inr (by simp [TracedStep.run, hTgt0, hTgt1, hTgt2, hTgt3])
        · simp [hacc] at hs
      · simp [h] at hs)
    (.ofCoreLowering arithFoldBefore_lower (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, arithFoldBeforeFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 2
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at ht
        split at ht <;> cases ht
        obtain ⟨s1, s2, s3, hTgt0, hTgt1, hTgt2, hTgt3⟩ :=
          arithFoldBeforeFullSsa_terminates runtime process call.args
        intro states events ⟨h0, hstep⟩
        have h1 := hstep 0; rw [h0, hTgt0] at h1; injection h1 with _ h1s
        have h2 := hstep 1; rw [← h1s, hTgt1] at h2; injection h2 with _ h2s
        have h3 := hstep 2; rw [← h2s, hTgt2] at h3; injection h3 with _ h3s
        have h4 := hstep 3; rw [← h3s, hTgt3] at h4; cases h4
      · simp [h] at ht))

/-- Stage 2: real Aeneas-extracted `opt.fold_one` (`opt.fold.fold_function` +
`opt.rewrite.cleanup`, `arithFold_eval`) transforming `arithFoldBeforeProg` into
`arithFoldAfterProg` (`arithFoldAfterProg_ne_before`). -/
theorem arithFoldCoreStage :
    ProductionOptStage (fun _ => True) arithFoldBeforeFullSsa arithFoldAfterFullSsa := by
  have _hFold := arithFold_eval
  have _hNe := arithFoldAfterProg_ne_before
  refine .ofRefines
    { exports := fun call => by
        simp only [ExportedCall.entry, arithFoldBeforeFullSsa_exports_eq, arithFoldAfterFullSsa_exports_eq]
      signatures := by
        simp [arithFoldBeforeFullSsa_funs_eq, arithFoldAfterFullSsa_funs_eq]
      atoms := rfl }
    (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, arithFoldBeforeFullSsa_exports_eq] at hs
      simp only [ExportedCall.entry, arithFoldAfterFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 2
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at hs ht
        by_cases hacc : call.args.all CallRep.term.accepts = true
        · simp only [hacc, ↓reduceIte] at hs ht
          cases hs; cases ht
          obtain ⟨s1, s2, s3, hSrc0, hSrc1, hSrc2, hSrc3⟩ :=
            arithFoldBeforeFullSsa_terminates runtime process call.args
          obtain ⟨t1, hTgt0, hTgt1⟩ :=
            arithFoldAfterFullSsa_terminates runtime process call.args
          refine arith_refines_of_quiet_return runtime (x := .int 27) (kp := 4)
            (by simp [TracedStep.run, hSrc0, hSrc1, hSrc2, hSrc3]) ?_
          intro fuel
          cases fuel with
          | zero => exact Or.inl ⟨_, rfl⟩
          | succ n =>
            cases n with
            | zero => exact Or.inl ⟨t1, by simp [TracedStep.run, hTgt0]⟩
            | succ _ => exact Or.inr (by simp [TracedStep.run, hTgt0, hTgt1])
        · simp [hacc] at hs
      · simp [h] at hs)
    (.ofCoreLowering arithFoldAfter_lower (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, arithFoldAfterFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 2
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at ht
        split at ht <;> cases ht
        obtain ⟨t1, hTgt0, hTgt1⟩ :=
          arithFoldAfterFullSsa_terminates runtime process call.args
        intro states events ⟨h0, hstep⟩
        have h1 := hstep 0; rw [h0, hTgt0] at h1; injection h1 with _ h1s
        have h2 := hstep 1; rw [← h1s, hTgt1] at h2; cases h2
      · simp [h] at ht))

/-- Real 2-instruction arithmetic/load machine-op sequence:
1. `MovRI 0 15` (load immediate `15` into register 0)
2. `AluRI .Add 0 12` (add immediate `12` to register 0, producing `27`). -/
def arithMachOps : Slice mach.MachOp :=
  Slice.from
    [ .MovRI 0#u8 15#u64,
      .AluRI .Add 0#u8 12#i32 ] (by scalar_tac)

theorem arith_ops_get {i : Nat} {op : mach.MachOp} (h : arithMachOps.val[i]? = some op) :
    (i = 0 ∧ op = .MovRI 0#u8 15#u64) ∨ (i = 1 ∧ op = .AluRI .Add 0#u8 12#i32) := by
  change ([mach.MachOp.MovRI 0#u8 15#u64, .AluRI .Add 0#u8 12#i32] : List mach.MachOp)[i]? = some op at h
  rcases i with _ | _ | i
  · exact Or.inl ⟨rfl, Option.some.inj h.symm⟩
  · exact Or.inr ⟨rfl, Option.some.inj h.symm⟩
  · simp at h

theorem arith_labels : Sim.LocalLabels arithMachOps.val 0 := by
  have hn : ∀ i l, ¬ Sim.LabelAt arithMachOps.val l i := by
    intro i l h
    rcases arith_ops_get h with ⟨_, h0⟩ | ⟨_, h1⟩
    · cases h0
    · cases h1
  refine ⟨fun i l h => (hn i l h).elim, fun i _ l h _ => (hn i l h).elim, ?_⟩
  intro i cc l h
  rcases arith_ops_get h with ⟨_, h0⟩ | ⟨_, h1⟩
  · cases cc <;> cases h0
  · cases cc <;> cases h1

def arithMachMid : Sim.MState :=
  (Sim.EndToEnd.exampleMachine.set 0 15).adv

def arithMachFinal : Sim.MState :=
  (Sim.effAluRI .Add 0 12#i32 arithMachMid).adv

theorem arithMachFinal_pc : arithMachFinal.pc = 2 := rfl

theorem arithMachFinal_r0 : arithMachFinal.regs 0 = 27 := by
  decide

theorem arith_ops_run :
    Mach.Star (Sim.machLTS arithMachOps.val) Sim.EndToEnd.exampleMachine [] arithMachFinal := by
  have hstep0 : (Sim.machLTS arithMachOps.val).step Sim.EndToEnd.exampleMachine none arithMachMid :=
    ⟨rfl, Sim.MachStep.movRI (d := 0#u8) (imm := 15#u64) rfl (by unfold Sim.IsGpr; decide)⟩
  have hstep1 : (Sim.machLTS arithMachOps.val).step arithMachMid none arithMachFinal :=
    ⟨rfl, Sim.MachStep.aluRI (op := .Add) (d := 0#u8) (imm := 12#i32) rfl (by unfold Sim.IsGpr; decide)⟩
  exact Mach.Star.step hstep0 (Mach.Star.step hstep1 (Mach.Star.refl _))

private def arithFoldAfterMidState : State Unit :=
  ((State.initial ⟨25, 0⟩ arithProcess [.int 20, .int 22]).withRegs
    ((State.initial ⟨25, 0⟩ arithProcess [.int 20, .int 22]).frame.regs.write 6 (.int 27))).atPc 1

private theorem arithFoldTarget_step0 :
    Sim.SsaToMach.FullTrace.step arithConstRuntime (optimizePrograms [] arithFoldAfterFullSsa)
      arithLayout (State.initial ⟨25, 0⟩ arithProcess [.int 20, .int 22]) =
      .next [] arithFoldAfterMidState := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb0 : (arithFoldAfterFullSsa.blocks 25)[0]? =
      some (.prim { op := .move, args := [.constant (.int 27)],
                    replacements := [6], failBlock := none }) := rfl
  unfold FullSsa.step
  change (match (arithFoldAfterFullSsa.blocks 25)[0]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec arithConstRuntime arithFoldAfterFullSsa
        (State.initial ⟨25, 0⟩ arithProcess [.int 20, .int 22]) b) = _
  rw [hb0]
  simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
    FullSsa.bindResults, State.advance, arithFoldAfterMidState, State.initial, State.withRegs, State.atPc]

private theorem arithFoldTarget_step1 :
    Sim.SsaToMach.FullTrace.step arithConstRuntime (optimizePrograms [] arithFoldAfterFullSsa)
      arithLayout arithFoldAfterMidState =
      .done [.evReturn (.int 27)] (.returned (.int 27)) := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb1 : (arithFoldAfterFullSsa.blocks 25)[1]? =
      some (.control (.retMany [.param 7])) := rfl
  unfold FullSsa.step
  change (match (arithFoldAfterFullSsa.blocks 25)[1]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec arithConstRuntime arithFoldAfterFullSsa arithFoldAfterMidState b) = _
  rw [hb1]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read,
    arithFoldAfterMidState, State.initial, State.withRegs, State.atPc, RegFile.write, returnValues]

private theorem arithFoldTarget_entry :
    arithCall.entry (optimizePrograms [] arithFoldAfterFullSsa) = some ⟨25, 0⟩ := rfl

private theorem arithFoldTarget_linked :
    (optimizePrograms [] arithFoldAfterFullSsa).RuntimeLinked arithConstRuntime :=
  Or.inr ⟨rfl, rfl⟩

private theorem arithFoldTarget_validCall :
    arithCall.ValidFor (optimizePrograms [] arithFoldAfterFullSsa) := by
  intro v hv
  simp only [arithCall, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact .int 20
  · exact .int 22

private noncomputable def arithMachOpSelection :
    MachOpSelection arithMachOps.val arithConstRuntime
      (Sim.SsaToMach.FullTrace.step arithConstRuntime (optimizePrograms [] arithFoldAfterFullSsa) arithLayout) where
  represents src s :=
    (src = State.initial ⟨25, 0⟩ arithProcess [.int 20, .int 22] ∧
      s.1.pc = 0 ∧ s.1.regs 0 = 0 ∧ s.2 = ()) ∨
    (src = arithFoldAfterMidState ∧ s.1.pc = 2 ∧ s.1.regs 0 = 27 ∧ s.2 = ())
  group s tr t :=
    s.1 = Sim.EndToEnd.exampleMachine ∧ t.1 = arithMachFinal ∧ s.2 = () ∧ t.2 = () ∧ tr = []
  stops s tr final :=
    s.1.pc = 2 ∧ s.1.regs 0 = 27 ∧ s.2 = () ∧
      tr = [.evReturn (.int 27)] ∧ final = .returned (.int 27)
  groupPath s tr t h := by
    obtain ⟨hs, ht, hw, hw', rfl⟩ := h
    refine ⟨rfl, hw.trans hw'.symm, ?_⟩
    rw [hs, ht]
    exact arith_ops_run
  stopFinal _ _ _ h := by
    obtain ⟨_, _, _, rfl, rfl⟩ := h
    exact Or.inl ⟨.int 27, rfl, rfl⟩
  step src s tr t hrep hgrp := by
    obtain ⟨hs, ht, hw, hw', rfl⟩ := hgrp
    rcases hrep with ⟨rfl, _, _, _⟩ | ⟨rfl, hpc, _, _⟩
    · refine ⟨arithFoldAfterMidState, [], arithFoldTarget_step0, ?_, rfl⟩
      exact Or.inr ⟨rfl, by rw [ht]; exact arithMachFinal_pc, by rw [ht]; exact arithMachFinal_r0, hw'⟩
    · rw [hs] at hpc; cases hpc
  finish src s tr final hrep hstop := by
    obtain ⟨hpc, _, _, rfl, rfl⟩ := hstop
    rcases hrep with ⟨rfl, hpc0, _, _⟩ | ⟨rfl, _, _, _⟩
    · rw [hpc0] at hpc; cases hpc
    · exact ⟨[.evReturn (.int 27)], arithFoldTarget_step1, rfl⟩

/-- Concrete end-to-end AArch64 witness from real 148-byte `arithConstBytes`
(`beam.decode_module` via `cbv`, ZERO `decodeOk` hypotheses!) through real
Aeneas-extracted `opt.fold_one` (`fold_function` + `cleanup`, `arithFold_eval`,
with `arithFoldAfterProg ≠ arithFoldBeforeProg`) all the way to real emitted
AArch64 machine code (`encode.aarch64.emit_ops` on `MovRI 0 15; AluRI .Add 0 12`),
verifying `cpu.x 0 = 27` and active `x27` preemption bound. -/
theorem example_arith_const_fold_to_a64 :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := arithSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 27)
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi arithConstRuntime (a64RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step arithConstRuntime
            (optimizePrograms [] arithFoldAfterFullSsa) arithLayout))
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
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, arithMachOps.val[i]? = some op → Sim.FragA64 op := by
    intro i op h
    rcases arith_ops_get h with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · change Sim.A64Reg 0; unfold Sim.A64Reg; decide
    · change Sim.A64Reg 0; unfold Sim.A64Reg; decide
  exact beam_bytes_after_production_pipeline_to_a64_charging
    (ProductionPipeline.cons bridgeArithToCoreStage
      (ProductionPipeline.cons arithFoldCoreStage (ProductionPipeline.nil _)))
    [] arithConstLinkage arithConstBytes arithConstRuntime trivial
    arithConstBeamModule arithConstBytes_decode
    ⟨arithConstFullBeam, arithConstBeamModule_representable⟩
    arithConstBytes_decodeToFullSsa
    e0 arithMachOps 0#u32 0#usize 0#u32 hf arith_labels
    (by change 40 < U32.max; scalar_tac) (by decide)
    (arithSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 27)) positiveCosts arithLayout
    arithCall arithProcess arithFoldTarget_linked arithFoldTarget_validCall arithFoldTarget_entry
    arithMachOpSelection.toCharging Sim.EndToEnd.exampleMachine rfl rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun addr pending m₀ m₁ _ cpu tr w₁ _ hfirst hlast hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hm1Eq, _, _, _, _⟩ := hgrp
      change m₁ = Sim.EndToEnd.exampleMachine at hm1Eq
      have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
      have hpm1 : pending m₁.pc = none := hm1Pc ▸ hfirst
      have hm1Match := ((Sim.a64_fused_match_boundary hpm1).mp hm₁).2
      rcases hrep with ⟨rfl, hm0Pc, h0, hw⟩ | ⟨rfl, hm0Pc, h27, _⟩
      · have hpm0 : pending m₀.pc = none := hm0Pc ▸ hfirst
        have hm0Match := ((Sim.a64_fused_match_boundary hpm0).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide),
            hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        exact Or.inl ⟨rfl, hm1Pc, hreg.symm.trans h0, hw⟩
      · have hpm0 : pending m₀.pc = none := hm0Pc ▸ hlast
        have hm0Match := ((Sim.a64_fused_match_boundary hpm0).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide),
            hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        have hm1r : m₁.regs 0 = 0 := by rw [hm1Eq]; rfl
        have hEq : (0 : BitVec 64) = 27 := by rw [← hm1r, ← hreg, h27]
        exact ((by decide : (0 : BitVec 64) ≠ 27) hEq).elim)
    (fun addr pending m₀ m₁ cpu tr fin w hfirst hlast hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      have hpm1 : pending m₁.pc = none := hm1Pc ▸ hlast
      have hm1Match := ((Sim.a64_fused_match_boundary hpm1).mp hm₁).2
      rcases hrep with ⟨rfl, hm0Pc, h0, _⟩ | ⟨rfl, hm0Pc, h27, _⟩
      · have hpm0 : pending m₀.pc = none := hm0Pc ▸ hfirst
        have hm0Match := ((Sim.a64_fused_match_boundary hpm0).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide),
            hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        have hEq : (0 : BitVec 64) = 27 := by rw [← h0, hreg, hm1r]
        exact ((by decide : (0 : BitVec 64) ≠ 27) hEq).elim
      · exact Or.inr ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun addr pending m cpu w v hlast hm hstop => by
      obtain ⟨hmPc, hm27, _, htr, _⟩ := hstop
      cases htr
      have hpm : pending m.pc = none := hmPc ▸ hlast
      have hmMatch := ((Sim.a64_fused_match_boundary hpm).mp hm).2
      exact ⟨(hmMatch.regs 0 (by unfold Sim.A64Reg; decide)).trans hm27, rfl⟩)
    (fun _ _ _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)

/-- Concrete end-to-end x86-64 witness from real 148-byte `arithConstBytes`
(`beam.decode_module` via `cbv`, ZERO `decodeOk` hypotheses!) through real
Aeneas-extracted `opt.fold_one` (`fold_function` + `cleanup`, `arithFold_eval`,
with `arithFoldAfterProg ≠ arithFoldBeforeProg`) all the way to real emitted
x86-64 machine code (`encode.x86_64.emit_ops` on `MovRI 0 15; AluRI .Add 0 12`),
verifying `cpu.r 0 = 27` and active `r14` preemption bound. -/
theorem example_arith_const_fold_to_x86 :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := arithSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 27)
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi arithConstRuntime (x86RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step arithConstRuntime
            (optimizePrograms [] arithFoldAfterFullSsa) arithLayout))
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
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, arithMachOps.val[i]? = some op → Sim.FragX86 op := by
    intro i op h
    rcases arith_ops_get h with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp [Sim.FragX86]
    · simp [Sim.FragX86]
  exact beam_bytes_after_production_pipeline_to_x86_charging
    (ProductionPipeline.cons bridgeArithToCoreStage
      (ProductionPipeline.cons arithFoldCoreStage (ProductionPipeline.nil _)))
    [] arithConstLinkage arithConstBytes arithConstRuntime trivial
    arithConstBeamModule arithConstBytes_decode
    ⟨arithConstFullBeam, arithConstBeamModule_representable⟩
    arithConstBytes_decodeToFullSsa
    e0 arithMachOps 0#u32 0#usize 0#u32 hf arith_labels
    (by change 20 < U32.max; scalar_tac) (by decide)
    (arithSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 27)) positiveCosts arithLayout
    arithCall arithProcess arithFoldTarget_linked arithFoldTarget_validCall arithFoldTarget_entry
    arithMachOpSelection.toCharging Sim.EndToEnd.exampleMachine rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun addr m₀ m₁ _ cpu tr w₁ _ hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hm1Eq, _, _, _, _⟩ := hgrp
      change m₁ = Sim.EndToEnd.exampleMachine at hm1Eq
      have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
      rcases hrep with ⟨rfl, _, h0, hw⟩ | ⟨rfl, _, h27, _⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        exact Or.inl ⟨rfl, hm1Pc, hreg.symm.trans h0, hw⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        have hm1r : m₁.regs 0 = 0 := by rw [hm1Eq]; rfl
        have hEq : (0 : BitVec 64) = 27 := by rw [← hm1r, ← hreg, h27]
        exact ((by decide : (0 : BitVec 64) ≠ 27) hEq).elim)
    (fun addr m₀ m₁ cpu tr fin w hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      rcases hrep with ⟨rfl, _, h0, _⟩ | ⟨rfl, _, _, _⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        have hEq : (0 : BitVec 64) = 27 := by rw [← h0, hreg, hm1r]
        exact ((by decide : (0 : BitVec 64) ≠ 27) hEq).elim
      · exact Or.inr ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun addr m cpu w v hm hstop => by
      obtain ⟨_, hm27, _, htr, _⟩ := hstop
      cases htr
      exact ⟨(hm.2.regs 0 (by decide)).trans hm27, rfl⟩)
    (fun _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)

end BeamcProofs.Opt.FullPassSound.ProductionDriverStages
