import BeamcProofs.Opt.FullPassSound.All12.EmittedIsaYieldAndMultiPass
import BeamcProofs.Opt.Extracted.PipelineFinish
import BeamcProofs.Opt.Extracted.PipelineLoops
import BeamcProofs.Opt.Extracted.PipelineSroa
import BeamcProofs.Opt.Extracted.PipelineRound
import BeamcProofs.Opt.Extracted.PipelineScalar

namespace BeamcProofs.Opt.FullPassSound.ProductionDriverStages

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Frontend Spec FullMachine
open Sim (EventABI EventReductionRun EventState redsNat
  a64LTS a64RedsBackend x86LTS x86RedsBackend)
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open Sim.EndToEnd (TraceSelection SelectedTrace exampleOps example_ops_get example_labels
  exampleMachine example_op_run)
open Opt.Extracted
open BeamcProofs.Opt.FullPassSound.EmittedIsaExamples
open BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass

/-! ## Section 1: `ProductionOptStage` & `ProductionPipeline` combinators for `BeamcCore.Opt.Stages` -/

/-- Lift `opt.opt_fold_done` into a `ProductionOptStage` with zero extra
boundary or progress obligations (`Pipeline.fold_done_preserves_program`). -/
theorem ProductionOptStage.ofOptFoldDone (contract : ProgramPassContract)
    {run out : opt.OptRun} (ran : opt.opt_fold_done run = ok out)
    {external : Exports} {source target : FullSsa.Program}
    (before : CoreToFullSsa.program run.p external = some source)
    (after : CoreToFullSsa.program out.p external = some target) :
    ProductionOptStage contract source target := by
  have same : source = target := by
    rw [Pipeline.fold_done_preserves_program ran, before] at after
    exact Option.some.inj after
  exact .ofIdentity contract same

/-- Lift `opt.opt_tco_done` into a `ProductionOptStage` with zero extra
boundary or progress obligations (`Pipeline.tco_done_preserves_program`). -/
theorem ProductionOptStage.ofOptTcoDone (contract : ProgramPassContract)
    {run out : opt.OptRun} (ran : opt.opt_tco_done run = ok out)
    {external : Exports} {source target : FullSsa.Program}
    (before : CoreToFullSsa.program run.p external = some source)
    (after : CoreToFullSsa.program out.p external = some target) :
    ProductionOptStage contract source target := by
  have same : source = target := by
    rw [Pipeline.tco_done_preserves_program ran, before] at after
    exact Option.some.inj after
  exact .ofIdentity contract same

/-- Lift `opt.opt_prepare_rounds` into a `ProductionOptStage` with zero extra
boundary or progress obligations (`Pipeline.prepare_rounds_preserves_program`). -/
theorem ProductionOptStage.ofOptPrepareRounds (contract : ProgramPassContract)
    {run out : opt.OptRun} (ran : opt.opt_prepare_rounds run = ok out)
    {external : Exports} {source target : FullSsa.Program}
    (before : CoreToFullSsa.program run.p external = some source)
    (after : CoreToFullSsa.program out.p external = some target) :
    ProductionOptStage contract source target := by
  have same : source = target := by
    rw [Pipeline.prepare_rounds_preserves_program ran, before] at after
    exact Option.some.inj after
  exact .ofIdentity contract same

/-- Lift `opt.opt_finish_flags` into a `ProductionOptStage` with zero extra
boundary or progress obligations (either unchanged when `fell_back = true`, or
projection-preserving via `EscapeFlags.sanitize_flags_rows`). -/
theorem ProductionOptStage.ofOptFinishFlags (contract : ProgramPassContract)
    {before after : opt.OptRun} {plan : witness.ProgramWitness}
    (ran : opt.opt_finish_flags before plan = ok after)
    {external : Exports} {source target : FullSsa.Program}
    (sourceCode : CoreToFullSsa.program before.p external = some source)
    (targetCode : CoreToFullSsa.program after.p external = some target) :
    ProductionOptStage contract source target := by
  have same : source = target := by
    unfold opt.opt_finish_flags at ran
    obtain ⟨_, _, next⟩ := (bind_eq_ok _ _ _).mp ran
    split at next
    · cases ok_injective next
      rw [sourceCode] at targetCode
      exact Option.some.inj targetCode
    · obtain ⟨⟨_, _⟩, sanitized, saved⟩ := (bind_eq_ok _ _ _).mp next
      cases ok_injective saved
      rw [EscapeFlags.program_projection
        ((EscapeFlags.sanitize_flags_rows sanitized).1.weaken (fun _ _ h => h.1)) external,
        targetCode] at sourceCode
      exact Option.some.inj sourceCode.symm
  exact .ofIdentity contract same

/-- Lift the safe fallback branch (`run.empty = false`, `run.fell_back = true ∨ valid = false`)
of `opt.opt_result` into a `ProductionOptStage` with zero extra obligations:
`opt.opt_result` returns a structural clone of `original` (`Pipeline.result_fallback`). -/
theorem ProductionOptStage.ofOptResultFallback (contract : ProgramPassContract)
    {run : opt.OptRun} {original output : ssa.SsaProgram} {valid : Bool} {stats : opt.OptStats}
    (nonempty : run.empty = false)
    (failed : run.fell_back = true ∨ valid = false)
    (result : opt.opt_result run original valid = ok (output, stats))
    {external : Exports} {source target : FullSsa.Program}
    (sourceCode : CoreToFullSsa.program original external = some source)
    (targetCode : CoreToFullSsa.program output external = some target) :
    ProductionOptStage contract source target := by
  have same : source = target := by
    rw [Pipeline.result_fallback run original valid nonempty failed] at result
    have hEq : original = output := congrArg Prod.fst (ok_injective result)
    subst hEq
    rw [sourceCode] at targetCode
    exact Option.some.inj targetCode
  exact .ofIdentity contract same

/-- Unified `ProductionPipeline` combinator for the real `opt.opt_result`
driver epilogue, covering ALL three production paths:
1. `run.empty = true` (adopts `run.p` via `adopted`);
2. `run.empty = false ∧ run.fell_back = false ∧ valid = true` (adopts `run.p` via `adopted`);
3. `run.empty = false ∧ (run.fell_back = true ∨ valid = false)` (safely falls back
   to a structural clone of `original` with zero refinement obligations on the
   discarded `run.p`). -/
theorem ProductionPipeline.ofOptResult {contract : ProgramPassContract}
    {run : opt.OptRun} {original output : ssa.SsaProgram} {valid : Bool} {stats : opt.OptStats}
    (result : opt.opt_result run original valid = ok (output, stats))
    {external : Exports} {source runTarget outputTarget : FullSsa.Program}
    (sourceCode : CoreToFullSsa.program original external = some source)
    (runCode : CoreToFullSsa.program run.p external = some runTarget)
    (outputCode : CoreToFullSsa.program output external = some outputTarget)
    (adopted : run.empty = true ∨ (run.fell_back = false ∧ valid = true) →
      ProductionPipeline contract source runTarget) :
    ProductionPipeline contract source outputTarget := by
  cases hempty : run.empty with
  | true =>
    rw [Pipeline.result_empty run original valid hempty] at result
    have hEq : run.p = output := congrArg Prod.fst (ok_injective result)
    subst hEq
    have hTgt : runTarget = outputTarget := Option.some.inj (runCode.symm.trans outputCode)
    subst hTgt
    exact adopted (.inl hempty)
  | false =>
    cases hfb : run.fell_back with
    | true =>
      exact ProductionPipeline.cons
        (ProductionOptStage.ofOptResultFallback contract hempty (.inl hfb) result sourceCode outputCode)
        (ProductionPipeline.nil _)
    | false =>
      cases valid with
      | false =>
        exact ProductionPipeline.cons
          (ProductionOptStage.ofOptResultFallback contract hempty (.inr rfl) result sourceCode outputCode)
          (ProductionPipeline.nil _)
      | true =>
        rw [Pipeline.result_valid run original hfb] at result
        have hEq : run.p = output := congrArg Prod.fst (ok_injective result)
        subst hEq
        have hTgt : runTarget = outputTarget := Option.some.inj (runCode.symm.trans outputCode)
        subst hTgt
        exact adopted (.inr ⟨hfb, rfl⟩)

/-- Lift the real `opt.opt_fold` driver stage (`Pipeline.fold_refines`) into a
`ProductionOptStage`, automatically discharging `PreemptionCertificate` from
`CoreToFullSsa.program` lowering. -/
theorem ProductionOptStage.ofOptFold {contract : ProgramPassContract}
    {run out : opt.OptRun} (ran : opt.opt_fold run = ok out)
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (targetLowered : CoreToFullSsa.program out.p external = some (program out.p))
    (boundary : StageBoundary (program run.p) (program out.p))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program run.p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program run.p) →
        call.entry (program out.p) = some t →
        call.entry (program run.p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
          initial run.p = State.initial s process call.args ∧
          initial out.p = State.initial t process call.args ∧
          (∀ {p q facts next i}, opt.fold.fold_function p i facts true = ok (q, next) →
            Pipeline.Between runtime program initial p q) ∧
          Pipeline.CleanupLink runtime program initial)
    (infinite : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program run.p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program run.p) →
        call.entry (program out.p) = some t →
        call.entry (program run.p) = some s →
        InfiniteTraceRefinesAt (FullSsa.step runtime (program out.p))
          (FullSsa.step runtime (program run.p))
          (State.initial t process call.args) (State.initial s process call.args)) :
    ProductionOptStage contract (program run.p) (program out.p) :=
  .ofRefines boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hSrc, hTgt, hFold, hClean⟩ :=
        links runtime valid linked call process validCall ht hs
      have href := Pipeline.fold_refines runtime ran program initial hFold hClean
      simpa [Pipeline.Between, hSrc, hTgt] using href)
    (.ofCoreLowering targetLowered infinite)

/-- Lift the real `opt.opt_inline` driver stage (`Pipeline.inline_refines`) into
a `ProductionOptStage`, discharging `PreemptionCertificate` from `CoreToFullSsa.program`. -/
theorem ProductionOptStage.ofOptInline {contract : ProgramPassContract}
    {run out : opt.OptRun} (ran : opt.opt_inline run = ok out)
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (targetLowered : CoreToFullSsa.program out.p external = some (program out.p))
    (boundary : StageBoundary (program run.p) (program out.p))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program run.p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program run.p) →
        call.entry (program out.p) = some t →
        call.entry (program run.p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
          initial run.p = State.initial s process call.args ∧
          initial out.p = State.initial t process call.args ∧
          ∀ {p q facts next key}, InlineSite.Production p q facts next key →
            ∃ related : State World → State World → Prop,
              related (initial p) (initial q) ∧
              ∀ (edit : InlineSite.Production p q facts next key) u v,
                ProgramSimulation.PairedReachable (FullSsa.step runtime (program p))
                  (FullSsa.step runtime (program q)) (initial p) (initial q) u v →
                related u v →
                InlineRefinement.Site runtime (program p) (program q) edit related u v)
    (infinite : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program run.p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program run.p) →
        call.entry (program out.p) = some t →
        call.entry (program run.p) = some s →
        InfiniteTraceRefinesAt (FullSsa.step runtime (program out.p))
          (FullSsa.step runtime (program run.p))
          (State.initial t process call.args) (State.initial s process call.args)) :
    ProductionOptStage contract (program run.p) (program out.p) :=
  .ofRefines boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hSrc, hTgt, hCov⟩ :=
        links runtime valid linked call process validCall ht hs
      have href := Pipeline.inline_refines runtime ran program initial hCov
      simpa [hSrc, hTgt] using href)
    (.ofCoreLowering targetLowered infinite)

/-- Lift the real `opt.opt_inline_tco` driver stage (`Pipeline.inline_tco_refines`)
into a `ProductionOptStage`. -/
theorem ProductionOptStage.ofOptInlineTco {contract : ProgramPassContract}
    {run out : opt.OptRun} (ran : opt.opt_inline_tco run = ok out)
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (targetLowered : CoreToFullSsa.program out.p external = some (program out.p))
    (boundary : StageBoundary (program run.p) (program out.p))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program run.p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program run.p) →
        call.entry (program out.p) = some t →
        call.entry (program run.p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
          initial run.p = State.initial s process call.args ∧
          initial out.p = State.initial t process call.args ∧
          (∀ {before after}, opt.opt_inline before = ok after →
            Pipeline.Between runtime program initial before.p after.p) ∧
          (∀ {p q facts next index n}, opt.tco.tco p index facts = ok (n, q, next) →
            Pipeline.Between runtime program initial p q) ∧
          (∀ {p f g i facts next n}, p.functions.val[i.val]? = some f →
            opt.bsm.hoist_starts f facts i = ok (n, g, next) →
            Pipeline.Between runtime program initial p (Pipeline.replaceFunction p i g)) ∧
          Pipeline.CleanupLink runtime program initial)
    (infinite : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program run.p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program run.p) →
        call.entry (program out.p) = some t →
        call.entry (program run.p) = some s →
        InfiniteTraceRefinesAt (FullSsa.step runtime (program out.p))
          (FullSsa.step runtime (program run.p))
          (State.initial t process call.args) (State.initial s process call.args)) :
    ProductionOptStage contract (program run.p) (program out.p) :=
  .ofRefines boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hSrc, hTgt, hInl, hTco, hHoist, hClean⟩ :=
        links runtime valid linked call process validCall ht hs
      have href := Pipeline.inline_tco_refines runtime ran program initial hInl hTco hHoist hClean
      simpa [Pipeline.Between, hSrc, hTgt] using href)
    (.ofCoreLowering targetLowered infinite)

/-- Lift the real `opt.opt_sroa_dualabi` driver stage (`Pipeline.sroa_dualabi_refines`)
into a `ProductionOptStage`. -/
theorem ProductionOptStage.ofOptSroaDualAbi {contract : ProgramPassContract}
    {run out : opt.OptRun} {plan : witness.ProgramWitness}
    (ran : opt.opt_sroa_dualabi run plan = ok out)
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (targetLowered : CoreToFullSsa.program out.p external = some (program out.p))
    (boundary : StageBoundary (program run.p) (program out.p))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program run.p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program run.p) →
        call.entry (program out.p) = some t →
        call.entry (program run.p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
          initial run.p = State.initial s process call.args ∧
          initial out.p = State.initial t process call.args ∧
          (∀ {before after fi arity} (edit : Sroa.AppliedOne before after fi arity),
            Nonempty (Sroa.ApplicationLink runtime (program before) (program after)
              (initial before) (initial after) edit)) ∧
          (∀ {before after known w wid}, opt.dualabi.valid before known w = ok true →
            DualAbi.Specialized before after (UScalar.cast .Usize w.func) wid
              w.param_types.deref w.ret_types.deref →
            Nonempty (DualAbi.Linked runtime (program before) (program after)
              (initial before) (initial after))))
    (infinite : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program run.p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program run.p) →
        call.entry (program out.p) = some t →
        call.entry (program run.p) = some s →
        InfiniteTraceRefinesAt (FullSsa.step runtime (program out.p))
          (FullSsa.step runtime (program run.p))
          (State.initial t process call.args) (State.initial s process call.args)) :
    ProductionOptStage contract (program run.p) (program out.p) :=
  .ofRefines boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hSrc, hTgt, hSroa, hDual⟩ :=
        links runtime valid linked call process validCall ht hs
      have href := Pipeline.sroa_dualabi_refines runtime ran program initial hSroa hDual
      simpa [Pipeline.Between, hSrc, hTgt] using href)
    (.ofCoreLowering targetLowered infinite)

/-- Lift the real `opt.opt_end_round_skipping` driver stage
(`Pipeline.end_round_skipping_refines`) into a `ProductionOptStage`. -/
theorem ProductionOptStage.ofOptEndRoundSkipping {contract : ProgramPassContract}
    {run out : opt.OptRun} {round : U32} {keep : opt.util.BitSet}
    {selected : alloc.vec.Vec Usize}
    (ran : opt.opt_end_round_skipping run round keep = ok (selected, out))
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (targetLowered : CoreToFullSsa.program out.p external = some (program out.p))
    (boundary : StageBoundary (program run.p) (program out.p))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program run.p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program run.p) →
        call.entry (program out.p) = some t →
        call.entry (program run.p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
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
                Specret.Site runtime (program p) (program q) actual related u v))
    (infinite : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program run.p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program run.p) →
        call.entry (program out.p) = some t →
        call.entry (program run.p) = some s →
        InfiniteTraceRefinesAt (FullSsa.step runtime (program out.p))
          (FullSsa.step runtime (program run.p))
          (State.initial t process call.args) (State.initial s process call.args)) :
    ProductionOptStage contract (program run.p) (program out.p) :=
  .ofRefines boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hSrc, hTgt, hRedir, hSpec⟩ :=
        links runtime valid linked call process validCall ht hs
      have href := Pipeline.end_round_skipping_refines runtime ran program initial hRedir hSpec
      simpa [Pipeline.Between, hSrc, hTgt] using href)
    (.ofCoreLowering targetLowered infinite)

/-- Lift the real `opt.opt_end_round` driver stage (`Pipeline.end_round_refines`)
into a `ProductionOptStage`. -/
theorem ProductionOptStage.ofOptEndRound {contract : ProgramPassContract}
    {run out : opt.OptRun} {round : U32}
    (ran : opt.opt_end_round run round = ok out)
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (targetLowered : CoreToFullSsa.program out.p external = some (program out.p))
    (boundary : StageBoundary (program run.p) (program out.p))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program run.p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program run.p) →
        call.entry (program out.p) = some t →
        call.entry (program run.p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
          initial run.p = State.initial s process call.args ∧
          initial out.p = State.initial t process call.args ∧
          ∀ {keep selected}, opt.util.BitSet.new 0#usize = ok keep →
            opt.opt_end_round_skipping run round keep = ok (selected, out) →
            Pipeline.Between runtime program initial run.p out.p)
    (infinite : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program run.p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program run.p) →
        call.entry (program out.p) = some t →
        call.entry (program run.p) = some s →
        InfiniteTraceRefinesAt (FullSsa.step runtime (program out.p))
          (FullSsa.step runtime (program run.p))
          (State.initial t process call.args) (State.initial s process call.args)) :
    ProductionOptStage contract (program run.p) (program out.p) :=
  .ofRefines boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hSrc, hTgt, hApply⟩ :=
        links runtime valid linked call process validCall ht hs
      have href := Pipeline.end_round_refines runtime ran program initial hApply
      simpa [Pipeline.Between, hSrc, hTgt] using href)
    (.ofCoreLowering targetLowered infinite)

/-- Lift the real `opt.scalar_pre` driver stage (`Pipeline.scalar_pre_refines`)
into a `ProductionOptStage`. -/
theorem ProductionOptStage.ofScalarPre {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {i : Usize} {st stats : opt.OptStats}
    (ran : opt.scalar_pre p facts i st = ok (q, next, stats))
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (boundary : StageBoundary (program p) (program q))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t →
        call.entry (program p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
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
          Pipeline.CleanupLink runtime program initial)
    (infinite : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t →
        call.entry (program p) = some s →
        InfiniteTraceRefinesAt (FullSsa.step runtime (program q))
          (FullSsa.step runtime (program p))
          (State.initial t process call.args) (State.initial s process call.args)) :
    ProductionOptStage contract (program p) (program q) :=
  .ofRefines boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hSrc, hTgt, hCmp, hFold, hPhis, hUnbox, hClean⟩ :=
        links runtime valid linked call process validCall ht hs
      have href := Pipeline.scalar_pre_refines runtime ran program initial
        hCmp hFold hPhis hUnbox hClean
      simpa [Pipeline.Between, hSrc, hTgt] using href)
    (.ofCoreLowering targetLowered infinite)

/-- Lift the real `opt.scalar_spec` driver stage (`Pipeline.scalar_spec_refines`)
into a `ProductionOptStage`. -/
theorem ProductionOptStage.ofScalarSpec {contract : ProgramPassContract}
    {run out : opt.OptRun} {i : Usize}
    (ran : opt.scalar_spec run i = ok out)
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (targetLowered : CoreToFullSsa.program out.p external = some (program out.p))
    (boundary : StageBoundary (program run.p) (program out.p))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program run.p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program run.p) →
        call.entry (program out.p) = some t →
        call.entry (program run.p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
          initial run.p = State.initial s process call.args ∧
          initial out.p = State.initial t process call.args ∧
          (∀ {before prepared header facts next},
            SpecLoop.Preparation before prepared i header facts next →
            Pipeline.Between runtime program initial before prepared) ∧
          (∀ {prepared output header worker body preheader facts next}
            (edit : SpecLoop.Version prepared output i header worker body preheader facts next),
            Nonempty (SpecLoop.Linked runtime (program prepared) (program output)
              (initial prepared) (initial output) edit)) ∧
          Pipeline.CleanupLink runtime program initial)
    (infinite : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program run.p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program run.p) →
        call.entry (program out.p) = some t →
        call.entry (program run.p) = some s →
        InfiniteTraceRefinesAt (FullSsa.step runtime (program out.p))
          (FullSsa.step runtime (program run.p))
          (State.initial t process call.args) (State.initial s process call.args)) :
    ProductionOptStage contract (program run.p) (program out.p) :=
  .ofRefines boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hSrc, hTgt, hPrep, hVer, hClean⟩ :=
        links runtime valid linked call process validCall ht hs
      have href := Pipeline.scalar_spec_refines runtime ran program initial hPrep hVer hClean
      simpa [Pipeline.Between, hSrc, hTgt] using href)
    (.ofCoreLowering targetLowered infinite)

/-- Lift the real `opt.scalar_post` driver stage (`Pipeline.scalar_post_refines`)
into a `ProductionOptStage`. -/
theorem ProductionOptStage.ofScalarPost {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {i : Usize} {st stats : opt.OptStats}
    (ran : opt.scalar_post p facts i st = ok (q, next, stats))
    (program : ssa.SsaProgram → FullSsa.Program)
    {external : Exports}
    (targetLowered : CoreToFullSsa.program q external = some (program q))
    (boundary : StageBoundary (program p) (program q))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t →
        call.entry (program p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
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
          Pipeline.CleanupLink runtime program initial)
    (infinite : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t →
        call.entry (program p) = some s →
        InfiniteTraceRefinesAt (FullSsa.step runtime (program q))
          (FullSsa.step runtime (program p))
          (State.initial t process call.args) (State.initial s process call.args)) :
    ProductionOptStage contract (program p) (program q) :=
  .ofRefines boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hSrc, hTgt, hPeep, hGvn, hLicm, hSink, hClean⟩ :=
        links runtime valid linked call process validCall ht hs
      have href := Pipeline.scalar_post_refines runtime ran program initial
        hPeep hGvn hLicm hSink hClean
      simpa [Pipeline.Between, hSrc, hTgt] using href)
    (.ofCoreLowering targetLowered infinite)

/-- Lift the real `opt.finish_one` per-function epilogue
(`Pipeline.finish_one_refines`) into a `ProductionOptStage`. -/
theorem ProductionOptStage.ofFinishOne {contract : ProgramPassContract}
    {input output : ssa.SsaFunction} (ran : opt.finish_one input = ok output)
    (program : ssa.SsaFunction → FullSsa.Program)
    {targetCore : ssa.SsaProgram} {external : Exports}
    (targetLowered : CoreToFullSsa.program targetCore external = some (program output))
    (boundary : StageBoundary (program input) (program output))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program input).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program input) →
        call.entry (program output) = some t →
        call.entry (program input) = some s →
        ∃ initial : ssa.SsaFunction → State World,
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
            ForwardRewrite.Refines runtime (program unrolled) (program g) (initial unrolled) (initial g)))
    (infinite : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program input).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program input) →
        call.entry (program output) = some t →
        call.entry (program input) = some s →
        InfiniteTraceRefinesAt (FullSsa.step runtime (program output))
          (FullSsa.step runtime (program input))
          (State.initial t process call.args) (State.initial s process call.args)) :
    ProductionOptStage contract (program input) (program output) :=
  .ofRefines boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hSrc, hTgt, hClean, hFwd⟩ :=
        links runtime valid linked call process validCall ht hs
      have href := Pipeline.finish_one_refines runtime ran program initial hClean hFwd
      simpa [hSrc, hTgt] using href)
    (.ofCoreLowering targetLowered infinite)

/-! ## Section 2: End-to-End Dual-ISA Master Theorems for `OptRun` + `opt_result` -/

/-- End-to-end AArch64 master theorem directly bridging raw `.beam` bytes
(`beam.decode_module`), a pre-driver `ProductionPipeline`, the real production
`opt.opt_result` driver epilogue (covering BOTH normal adoption and
`fell_back = true ∨ valid = false` safe fallback cloning), a post-result
`ProductionPipeline`, and real `encode.aarch64.emit_ops` with active `x27`
soft-realtime preemption bound under `costs`. -/
theorem beam_bytes_after_opt_driver_result_to_a64_charging {contract : ProgramPassContract}
    {source originalFullSsa runFullSsa outputFullSsa finalTarget : FullSsa.Program}
    (prePipeline : ProductionPipeline contract source originalFullSsa)
    {run : opt.OptRun} {original output : ssa.SsaProgram} {valid : Bool} {stats : opt.OptStats}
    (result : opt.opt_result run original valid = ok (output, stats))
    {external : Exports}
    (originalCode : CoreToFullSsa.program original external = some originalFullSsa)
    (runCode : CoreToFullSsa.program run.p external = some runFullSsa)
    (outputCode : CoreToFullSsa.program output external = some outputFullSsa)
    (adopted : run.empty = true ∨ (run.fell_back = false ∧ valid = true) →
      ProductionPipeline contract originalFullSsa runFullSsa)
    (postPipeline : ProductionPipeline contract outputFullSsa finalTarget)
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
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  have fullPipeline : ProductionPipeline contract source finalTarget :=
    prePipeline.append
      ((ProductionPipeline.ofOptResult result originalCode runCode outputCode adopted).append postPipeline)
  exact beam_bytes_after_production_pipeline_to_a64_charging fullPipeline passes link bytes runtime
    validRuntime beamModule decoded supported decodedSource e0 ops labels safepoints pb
    hf hl hbuf hsize abi costs layout call process linked validCall entry machSel
    m0 hm0Pc hm0Ov hm0Rep matchGroup matchStop abiReturn abiExit

/-- End-to-end x86-64 master theorem directly bridging raw `.beam` bytes
(`beam.decode_module`), a pre-driver `ProductionPipeline`, the real production
`opt.opt_result` driver epilogue (covering BOTH normal adoption and
`fell_back = true ∨ valid = false` safe fallback cloning), a post-result
`ProductionPipeline`, and real `encode.x86_64.emit_ops` with active `r14`
soft-realtime preemption bound under `costs`. -/
theorem beam_bytes_after_opt_driver_result_to_x86_charging {contract : ProgramPassContract}
    {source originalFullSsa runFullSsa outputFullSsa finalTarget : FullSsa.Program}
    (prePipeline : ProductionPipeline contract source originalFullSsa)
    {run : opt.OptRun} {original output : ssa.SsaProgram} {valid : Bool} {stats : opt.OptStats}
    (result : opt.opt_result run original valid = ok (output, stats))
    {external : Exports}
    (originalCode : CoreToFullSsa.program original external = some originalFullSsa)
    (runCode : CoreToFullSsa.program run.p external = some runFullSsa)
    (outputCode : CoreToFullSsa.program output external = some outputFullSsa)
    (adopted : run.empty = true ∨ (run.fell_back = false ∧ valid = true) →
      ProductionPipeline contract originalFullSsa runFullSsa)
    (postPipeline : ProductionPipeline contract outputFullSsa finalTarget)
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
    (m0 : Sim.MState) (hm0Ov : m0.mulOverflow = none)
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
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  have fullPipeline : ProductionPipeline contract source finalTarget :=
    prePipeline.append
      ((ProductionPipeline.ofOptResult result originalCode runCode outputCode adopted).append postPipeline)
  exact beam_bytes_after_production_pipeline_to_x86_charging fullPipeline passes link bytes runtime
    validRuntime beamModule decoded supported decodedSource e0 ops labels safepoints pb
    hf hl hbuf hsize abi costs layout call process linked validCall entry machSel
    m0 hm0Ov hm0Rep matchGroup matchStop abiReturn abiExit

/-! ## Section 3: Concrete 104-byte `.beam` (`identityBeamBytes`, zero `decodeOk`) Dual-ISA Witnesses -/

def emptyBitSet : opt.util.BitSet :=
  { words := alloc.vec.Vec.new _ }

def zeroOptStats : opt.OptStats :=
  { facts_accepted := 0#u32
    facts_rejected := 0#u32
    inlined := 0#u32
    tco_loops := 0#u32
    sroa_sites := 0#u32
    dual_abi := 0#u32
    gvn_removed := 0#u32
    licm_hoisted := 0#u32
    unboxed := 0#u32
    sroa_phis := 0#u32
    spec_loops := 0#u32
    escape := zeroEscapeStats
    flags_cleared := 0#u32
    bs_starts_hoisted := 0#u32
    spec_returns := 0#u32
    boxes_sunk := 0#u32
    fell_back := false }

def emptyProgramWitness : witness.ProgramWitness :=
  { type_hints := alloc.vec.Vec.new _
    inline_sites := alloc.vec.Vec.new _
    escape_hints := alloc.vec.Vec.new _
    regalloc := alloc.vec.Vec.new _
    value_facts := alloc.vec.Vec.new _
    sroa_returns := alloc.vec.Vec.new _
    noescape_params := alloc.vec.Vec.new _ }

/-- Concrete `OptRun` carrying `mkCoreProg afterMergeBlocksFn` (output of the
5-family real extracted pass chain on `multiPassCoreFn`). -/
def driverRun0 : opt.OptRun :=
  { p := mkCoreProg afterMergeBlocksFn
    fx := emptyFacts
    st := zeroOptStats
    origin := alloc.vec.Vec.new _
    input_bad := emptyBitSet
    keys := alloc.vec.Vec.new _
    specs := alloc.vec.Vec.new _
    no_spec := emptyBitSet
    fell_back := false
    empty := false }

/-- Exact post-`opt_fold_done` `OptRun` (`origin := [0#u32]`, `fx.exec := [{ words := [3#u64] }]`). -/
def driverRun1 : opt.OptRun :=
  { driverRun0 with
    fx := { emptyFacts with
      exec := alloc.vec.Vec.from
        [{ words := alloc.vec.Vec.from [3#u64] (by scalar_tac) }] (by scalar_tac) }
    origin := alloc.vec.Vec.from [0#u32] (by scalar_tac) }

/-- Exact post-`opt_prepare_rounds` `OptRun` (`no_spec` initialized to 2 words). -/
def driverRun2 : opt.OptRun :=
  { driverRun1 with
    no_spec := { words := alloc.vec.Vec.from [0#u64, 0#u64] (by scalar_tac) } }

section DriverEval

set_option maxHeartbeats 40000000
set_option cbv.maxSteps 600000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail

open Lean Meta in
local cbv_simproc ↓ resolveDriverBits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

attribute [local cbv_opaque] System.Platform.numBits U32.max Usize.max

@[local cbv_eval] private theorem drvPureEq {α : Type} (x : α) :
    (pure x : Result α) = ok x := rfl
@[local cbv_eval] private theorem drvBindTcEq {α β : Type} (x : Result α) (f : α → Result β) :
    (x >>= f) = Aeneas.Std.bind x f := rfl
@[local cbv_eval] private theorem drvUsizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem drvU32Max : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem drvScalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[local cbv_eval] private theorem drvScalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[local cbv_eval] private theorem drvIntMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[local cbv_eval] private theorem drvIntMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]

set_option maxHeartbeats 0 in
/-- Real Aeneas-extracted `opt.opt_fold_done` evaluated in Lean via `cbv`. -/
theorem driver_fold_done_eval :
    opt.opt_fold_done driverRun0 = ok driverRun1 := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

set_option maxHeartbeats 0 in
/-- Real Aeneas-extracted `opt.opt_prepare_rounds` evaluated in Lean via `cbv`. -/
theorem driver_prepare_rounds_eval :
    opt.opt_prepare_rounds driverRun1 = ok driverRun2 := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

set_option maxHeartbeats 0 in
/-- Real Aeneas-extracted `opt.opt_finish_flags` evaluated in Lean via `cbv`. -/
theorem driver_finish_flags_eval :
    opt.opt_finish_flags driverRun2 emptyProgramWitness = ok driverRun2 := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end DriverEval

/-- Real `opt.opt_result` normal adoption branch (`fell_back = false, valid = true`):
adopts the 5-family optimized program `mkCoreProg afterMergeBlocksFn` (distinct from
`mkCoreProg multiPassCoreFn`). -/
theorem driver_result_adopt_eval :
    opt.opt_result driverRun2 (mkCoreProg multiPassCoreFn) true =
      ok (mkCoreProg afterMergeBlocksFn, driverRun2.st) :=
  Pipeline.result_valid driverRun2 (mkCoreProg multiPassCoreFn) rfl

/-- Real `opt.opt_result` validation-failure safe fallback branch (`valid = false`):
clones and restores the original input `mkCoreProg multiPassCoreFn` and sets `fell_back := true`. -/
theorem driver_result_fallback_invalid_eval :
    opt.opt_result driverRun2 (mkCoreProg multiPassCoreFn) false =
      ok (mkCoreProg multiPassCoreFn, { driverRun2.st with fell_back := true }) :=
  Pipeline.result_fallback driverRun2 (mkCoreProg multiPassCoreFn) false rfl (.inr rfl)

/-- Real `opt.opt_result` explicit-fallback branch (`fell_back = true, valid = true`):
clones and restores the original input `mkCoreProg multiPassCoreFn` and preserves `fell_back := true`. -/
theorem driver_result_fallback_flag_eval :
    opt.opt_result { driverRun2 with fell_back := true } (mkCoreProg multiPassCoreFn) true =
      ok (mkCoreProg multiPassCoreFn, { driverRun2.st with fell_back := true }) :=
  Pipeline.result_fallback { driverRun2 with fell_back := true } (mkCoreProg multiPassCoreFn) true
    rfl (.inl rfl)

/-- Strict non-identity proof between the original pre-optimization program and
the program adopted by `driver_result_adopt_eval`. -/
theorem driver_adopted_ne_original :
    mkCoreProg afterMergeBlocksFn ≠ mkCoreProg multiPassCoreFn := by
  intro h
  have hv : (mkCoreProg afterMergeBlocksFn).functions.val = (mkCoreProg multiPassCoreFn).functions.val :=
    congrArg (fun p => p.functions.val) h
  change [afterMergeBlocksFn] = [multiPassCoreFn] at hv
  have hfn : afterMergeBlocksFn = multiPassCoreFn := (List.cons.inj hv).1
  have hlen : afterMergeBlocksFn.blocks.val.length = multiPassCoreFn.blocks.val.length :=
    congrArg (fun f => f.blocks.val.length) hfn
  change 2 = 3 at hlen
  omega

/-- Combined 8-stage `ProductionPipeline` from `multiPassFullSsa` to
`afterMergeBlocksFullSsa`, executing BOTH the 5-family extracted pass chain AND
the 3 real `BeamcCore.Opt.Stages` driver stages (`opt_fold_done`,
`opt_prepare_rounds`, `opt_finish_flags`). -/
theorem driverAdoptedInnerPipeline :
    ProductionPipeline (fun _ => True) multiPassFullSsa afterMergeBlocksFullSsa :=
  ProductionPipeline.cons
    (ProductionOptStage.ofEscapeApply (fun _ => True) multiPass_escape_run
      multiPassCoreSsa_lower multiPassCoreSsa_lower)
    (ProductionPipeline.cons multiPassRemoveUnreachableStage
      (ProductionPipeline.cons multiPassForwardParamsStage
        (ProductionPipeline.cons multiPassMergeBlocksStage
          (ProductionPipeline.cons
            (ProductionOptStage.ofCanonCmpsOnProjection (fun _ => True) multiPass_canon_cmps_run
              afterMergeBlocks_lower afterMergeBlocks_lower)
            (ProductionPipeline.cons
              (ProductionOptStage.ofOptFoldDone (fun _ => True) driver_fold_done_eval
                afterMergeBlocks_lower afterMergeBlocks_lower)
              (ProductionPipeline.cons
                (ProductionOptStage.ofOptPrepareRounds (fun _ => True) driver_prepare_rounds_eval
                  afterMergeBlocks_lower afterMergeBlocks_lower)
                (ProductionPipeline.cons
                  (ProductionOptStage.ofOptFinishFlags (fun _ => True) driver_finish_flags_eval
                    afterMergeBlocks_lower afterMergeBlocks_lower)
                  (ProductionPipeline.nil _))))))))

private def drvLayout : Sim.SsaToMach.FullTrace.Placement where
  place _ n := .gpr n
  slot _ l := match l with | .gpr n => some n | _ => none
  recover _ _ := rfl

private def drvSingleReturnAbi {S : Type} (done : S → Prop) : EventABI S Unit :=
  { definingModule := fun _ => 0
    bifAt := fun _ => none
    resumeBif := fun _ _ _ => False
    gcAt := fun _ _ _ => False
    exitAt := fun _ _ => False
    returnAt := fun s v => done s ∧ v = .int 42
    otherEvent := fun _ _ _ _ _ => False }

private theorem adoptTarget_step0 :
    Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] afterMergeBlocksFullSsa)
      drvLayout (State.initial ⟨0, 0⟩ identityProcess [.int 42]) =
      .done [.evReturn (.int 42)] (.returned (.int 42)) := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have h0 : (afterMergeBlocksFullSsa.blocks 0)[0]? = some (.control (.retMany [.param 1])) := rfl
  unfold FullSsa.step
  change (match (afterMergeBlocksFullSsa.blocks 0)[0]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec identityRuntime afterMergeBlocksFullSsa
        (State.initial ⟨0, 0⟩ identityProcess [.int 42]) b) = _
  rw [h0]
  simp [FullSsa.exec, FullSsa.execTerm, State.initial, FullSsa.Operand.read, returnValues]

private theorem adoptTarget_entry :
    identityCall.entry (optimizePrograms [] afterMergeBlocksFullSsa) = some ⟨0, 0⟩ := rfl

private theorem adoptTarget_linked :
    (optimizePrograms [] afterMergeBlocksFullSsa).RuntimeLinked identityRuntime :=
  Or.inr ⟨rfl, rfl⟩

private theorem adoptTarget_validCall :
    identityCall.ValidFor (optimizePrograms [] afterMergeBlocksFullSsa) := by
  intro v hv
  simp only [identityCall, List.mem_singleton] at hv
  subst hv
  exact .int 42

private noncomputable def adoptMachOpSelection :
    MachOpSelection exampleOps.val identityRuntime
      (Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] afterMergeBlocksFullSsa) drvLayout) where
  represents src s :=
    src = State.initial ⟨0, 0⟩ identityProcess [.int 42] ∧
      s.1.pc = 0 ∧ s.1.regs 0 = 0 ∧ s.2 = ()
  group _ _ _ := False
  stops s tr final :=
    s.1.pc = 0 ∧ s.1.regs 0 = 0 ∧ s.2 = () ∧
      tr = [.evReturn (.int 42)] ∧ final = .returned (.int 42)
  groupPath _ _ _ h := h.elim
  stopFinal _ _ _ h := by
    obtain ⟨_, _, _, rfl, rfl⟩ := h
    exact Or.inl ⟨.int 42, rfl, rfl⟩
  step _ _ _ _ _ h := h.elim
  finish src s tr final hrep hstop := by
    obtain ⟨rfl, _, _, _⟩ := hrep
    obtain ⟨_, _, _, rfl, rfl⟩ := hstop
    exact ⟨[.evReturn (.int 42)], adoptTarget_step0, rfl⟩

/-- Concrete AArch64 witness for the **normal adoption branch** of `opt.opt_result`
(`driver_result_adopt_eval`) chained with `opt_fold_done`, `opt_prepare_rounds`,
`opt_finish_flags`, and the 5-family extracted pass chain on real 104-byte
`identityBeamBytes` (zero `decodeOk` hypotheses!). -/
theorem example_opt_driver_adopt_to_a64 :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := drvSingleReturnAbi (fun _ : Sim.A64St => True)
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi identityRuntime (a64RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime
            (optimizePrograms [] afterMergeBlocksFullSsa) drvLayout))
        (native : EventState Sim.A64St Unit),
      encode.aarch64.emit_ops e0 exampleOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending exampleOps.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS exampleOps.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage identityBeamBytes original ∧
      identityCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage identityBeamBytes identityRuntime
          (State.initial sourceEntry identityProcess identityCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite identityLinkage identityBeamBytes identityRuntime
            (State.initial sourceEntry identityProcess identityCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep identityRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep identityRuntime
          (optimizePrograms [] afterMergeBlocksFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, exampleOps.val[i]? = some op → Sim.FragA64 op := by
    intro i op h
    rw [example_ops_get h]
    change Sim.A64Reg 0
    unfold Sim.A64Reg
    decide
  exact beam_bytes_after_opt_driver_result_to_a64_charging
    (ProductionPipeline.cons bridgeToMultiPassStage (ProductionPipeline.nil _))
    driver_result_adopt_eval multiPassCoreSsa_lower afterMergeBlocks_lower afterMergeBlocks_lower
    (fun _ => driverAdoptedInnerPipeline)
    (ProductionPipeline.nil _) [] identityLinkage identityBeamBytes identityRuntime trivial
    concreteIdentityBeamModule identityBeamBytes_decode
    ⟨concreteIdentityFullBeam, concreteIdentityBeamModule_representable⟩
    identityBeamBytes_decodeToFullSsa_concrete
    e0 exampleOps 0#u32 0#usize 0#u32 hf example_labels
    (by change 20 < U32.max; scalar_tac) (by decide)
    (drvSingleReturnAbi (fun _ : Sim.A64St => True)) positiveCosts drvLayout
    identityCall identityProcess adoptTarget_linked adoptTarget_validCall adoptTarget_entry
    adoptMachOpSelection.toCharging exampleMachine rfl rfl ⟨rfl, rfl, rfl, rfl⟩
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hgrp _ _ => hgrp.elim)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hstop _ hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      obtain ⟨rfl, _, _, _⟩ := hrep
      exact ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun _ _ _ _ _ _ _ _ hstop => by
      obtain ⟨_, _, _, htr, _⟩ := hstop
      cases htr
      exact ⟨trivial, rfl⟩)
    (fun _ _ _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)

/-- Concrete x86-64 witness for the **normal adoption branch** of `opt.opt_result`
(`driver_result_adopt_eval`) chained with `opt_fold_done`, `opt_prepare_rounds`,
`opt_finish_flags`, and the 5-family extracted pass chain on real 104-byte
`identityBeamBytes` (zero `decodeOk` hypotheses!). -/
theorem example_opt_driver_adopt_to_x86 :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := drvSingleReturnAbi (fun _ : Sim.X86St => True)
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi identityRuntime (x86RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime
            (optimizePrograms [] afterMergeBlocksFullSsa) drvLayout))
        (native : EventState Sim.X86St Unit),
      encode.x86_64.emit_ops e0 exampleOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS exampleOps.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage identityBeamBytes original ∧
      identityCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage identityBeamBytes identityRuntime
          (State.initial sourceEntry identityProcess identityCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite identityLinkage identityBeamBytes identityRuntime
            (State.initial sourceEntry identityProcess identityCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep identityRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep identityRuntime
          (optimizePrograms [] afterMergeBlocksFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, exampleOps.val[i]? = some op → Sim.FragX86 op := by
    intro i op h
    rw [example_ops_get h]
    simp [Sim.FragX86]
  exact beam_bytes_after_opt_driver_result_to_x86_charging
    (ProductionPipeline.cons bridgeToMultiPassStage (ProductionPipeline.nil _))
    driver_result_adopt_eval multiPassCoreSsa_lower afterMergeBlocks_lower afterMergeBlocks_lower
    (fun _ => driverAdoptedInnerPipeline)
    (ProductionPipeline.nil _) [] identityLinkage identityBeamBytes identityRuntime trivial
    concreteIdentityBeamModule identityBeamBytes_decode
    ⟨concreteIdentityFullBeam, concreteIdentityBeamModule_representable⟩
    identityBeamBytes_decodeToFullSsa_concrete
    e0 exampleOps 0#u32 0#usize 0#u32 hf example_labels
    (by change 10 < U32.max; scalar_tac) (by decide)
    (drvSingleReturnAbi (fun _ : Sim.X86St => True)) positiveCosts drvLayout
    identityCall identityProcess adoptTarget_linked adoptTarget_validCall adoptTarget_entry
    adoptMachOpSelection.toCharging exampleMachine rfl ⟨rfl, rfl, rfl, rfl⟩
    (fun _ _ _ _ _ _ _ _ _ _ hgrp _ _ => hgrp.elim)
    (fun _ _ _ _ _ _ _ _ _ hstop _ hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      obtain ⟨rfl, _, _, _⟩ := hrep
      exact ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun _ _ _ _ _ _ hstop => by
      obtain ⟨_, _, _, htr, _⟩ := hstop
      cases htr
      exact ⟨trivial, rfl⟩)
    (fun _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)

/-! ### Safe fallback path witnesses (`valid = false` and `fell_back = true`) -/

private def fallbackMidState : State Unit :=
  ((State.initial ⟨0, 0⟩ identityProcess [.int 42]).withRegs
    ((State.initial ⟨0, 0⟩ identityProcess [.int 42]).frame.regs.write 2 (.int 42))).atPc 1

private theorem fallbackTarget_step0 :
    Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] multiPassFullSsa)
      drvLayout (State.initial ⟨0, 0⟩ identityProcess [.int 42]) =
      .next [] fallbackMidState := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have h0 : (multiPassFullSsa.blocks 0)[0]? =
      some (.control (.condBr (.constant (.bool true)) ⟨1, [(2, .param 1)]⟩ ⟨1, [(2, .param 1)]⟩)) := rfl
  unfold FullSsa.step
  change (match (multiPassFullSsa.blocks 0)[0]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec identityRuntime multiPassFullSsa
        (State.initial ⟨0, 0⟩ identityProcess [.int 42]) b) = _
  rw [h0]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.execEdge, State.initial, State.withRegs,
    fallbackMidState, FullSsa.Operand.read, jump]

private theorem fallbackTarget_step1 :
    Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] multiPassFullSsa)
      drvLayout fallbackMidState =
      .done [.evReturn (.int 42)] (.returned (.int 42)) := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have h1 : (multiPassFullSsa.blocks 0)[1]? = some (.control (.retMany [.param 3])) := rfl
  unfold FullSsa.step
  change (match (multiPassFullSsa.blocks 0)[1]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec identityRuntime multiPassFullSsa fallbackMidState b) = _
  rw [h1]
  simp [FullSsa.exec, FullSsa.execTerm, fallbackMidState, State.atPc, State.withRegs,
    State.initial, FullSsa.Operand.read, RegFile.write, returnValues]

private theorem fallbackTarget_entry :
    identityCall.entry (optimizePrograms [] multiPassFullSsa) = some ⟨0, 0⟩ := rfl

private theorem fallbackTarget_linked :
    (optimizePrograms [] multiPassFullSsa).RuntimeLinked identityRuntime :=
  Or.inr ⟨rfl, rfl⟩

private theorem fallbackTarget_validCall :
    identityCall.ValidFor (optimizePrograms [] multiPassFullSsa) := by
  intro v hv
  simp only [identityCall, List.mem_singleton] at hv
  subst hv
  exact .int 42

private noncomputable def fallbackMachOpSelection :
    MachOpSelection exampleOps.val identityRuntime
      (Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] multiPassFullSsa) drvLayout) where
  represents src s :=
    (src = State.initial ⟨0, 0⟩ identityProcess [.int 42] ∧
      s.1.pc = 0 ∧ s.1.regs 0 = 0 ∧ s.2 = ()) ∨
    (src = fallbackMidState ∧ s.1.pc = 1 ∧ s.1.regs 0 = 42 ∧ s.2 = ())
  group s tr t :=
    s.1 = exampleMachine ∧ t.1 = (exampleMachine.set 0 42).adv ∧ s.2 = () ∧ t.2 = () ∧ tr = []
  stops s tr final :=
    s.1.pc = 1 ∧ s.1.regs 0 = 42 ∧ s.2 = () ∧
      tr = [.evReturn (.int 42)] ∧ final = .returned (.int 42)
  groupPath s tr t h := by
    obtain ⟨hs, ht, hw, hw', rfl⟩ := h
    refine ⟨rfl, hw.trans hw'.symm, ?_⟩
    rw [hs, ht]
    exact example_op_run
  stopFinal _ _ _ h := by
    obtain ⟨_, _, _, rfl, rfl⟩ := h
    exact Or.inl ⟨.int 42, rfl, rfl⟩
  step src s tr t hrep hgrp := by
    obtain ⟨hs, ht, hw, hw', rfl⟩ := hgrp
    rcases hrep with ⟨rfl, _, _, _⟩ | ⟨rfl, hpc, h42, _⟩
    · refine ⟨fallbackMidState, [], fallbackTarget_step0, ?_, rfl⟩
      exact Or.inr ⟨rfl, by rw [ht]; rfl, by rw [ht]; rfl, hw'⟩
    · rw [hs] at hpc
      cases hpc
  finish src s tr final hrep hstop := by
    obtain ⟨hpc, _, _, rfl, rfl⟩ := hstop
    rcases hrep with ⟨rfl, hpc0, _, _⟩ | ⟨rfl, _, _, _⟩
    · rw [hpc0] at hpc; cases hpc
    · exact ⟨[.evReturn (.int 42)], fallbackTarget_step1, rfl⟩

/-- Concrete AArch64 witness for the **validation-failure safe fallback branch**
(`valid = false`) of `opt.opt_result` (`driver_result_fallback_invalid_eval`) on
real 104-byte `identityBeamBytes` (zero `decodeOk` hypotheses! Note that the
discarded `driverRun2.p` requires ZERO refinement proof). -/
theorem example_opt_driver_fallback_invalid_to_a64 :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := drvSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 42)
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi identityRuntime (a64RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime
            (optimizePrograms [] multiPassFullSsa) drvLayout))
        (native : EventState Sim.A64St Unit),
      encode.aarch64.emit_ops e0 exampleOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending exampleOps.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS exampleOps.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage identityBeamBytes original ∧
      identityCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage identityBeamBytes identityRuntime
          (State.initial sourceEntry identityProcess identityCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite identityLinkage identityBeamBytes identityRuntime
            (State.initial sourceEntry identityProcess identityCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep identityRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep identityRuntime
          (optimizePrograms [] multiPassFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, exampleOps.val[i]? = some op → Sim.FragA64 op := by
    intro i op h
    rw [example_ops_get h]
    change Sim.A64Reg 0
    unfold Sim.A64Reg
    decide
  exact beam_bytes_after_opt_driver_result_to_a64_charging
    (ProductionPipeline.cons bridgeToMultiPassStage (ProductionPipeline.nil _))
    driver_result_fallback_invalid_eval multiPassCoreSsa_lower afterMergeBlocks_lower multiPassCoreSsa_lower
    (fun h => by rcases h with h | ⟨_, h⟩ <;> cases h)
    (ProductionPipeline.nil _) [] identityLinkage identityBeamBytes identityRuntime trivial
    concreteIdentityBeamModule identityBeamBytes_decode
    ⟨concreteIdentityFullBeam, concreteIdentityBeamModule_representable⟩
    identityBeamBytes_decodeToFullSsa_concrete
    e0 exampleOps 0#u32 0#usize 0#u32 hf example_labels
    (by change 20 < U32.max; scalar_tac) (by decide)
    (drvSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 42)) positiveCosts drvLayout
    identityCall identityProcess fallbackTarget_linked fallbackTarget_validCall fallbackTarget_entry
    fallbackMachOpSelection.toCharging exampleMachine rfl rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun addr pending m₀ m₁ _ cpu tr w₁ _ hfirst hlast hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hm1Eq, _, _, _, _⟩ := hgrp
      change m₁ = exampleMachine at hm1Eq
      have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
      have hpm1 : pending m₁.pc = none := hm1Pc ▸ hfirst
      have hm1Match := ((Sim.a64_fused_match_boundary hpm1).mp hm₁).2
      rcases hrep with ⟨rfl, hm0Pc, h0, hw⟩ | ⟨rfl, hm0Pc, h42, _⟩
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
        have hEq : (0 : BitVec 64) = 42 := by rw [← hm1r, ← hreg, h42]
        exact ((by decide : (0 : BitVec 64) ≠ 42) hEq).elim)
    (fun addr pending m₀ m₁ cpu tr fin w hfirst hlast hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      have hpm1 : pending m₁.pc = none := hm1Pc ▸ hlast
      have hm1Match := ((Sim.a64_fused_match_boundary hpm1).mp hm₁).2
      rcases hrep with ⟨rfl, hm0Pc, h0, _⟩ | ⟨rfl, hm0Pc, h42, _⟩
      · have hpm0 : pending m₀.pc = none := hm0Pc ▸ hfirst
        have hm0Match := ((Sim.a64_fused_match_boundary hpm0).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide),
            hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        have hEq : (0 : BitVec 64) = 42 := by rw [← h0, hreg, hm1r]
        exact ((by decide : (0 : BitVec 64) ≠ 42) hEq).elim
      · exact Or.inr ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun addr pending m cpu w v hlast hm hstop => by
      obtain ⟨hmPc, hm42, _, htr, _⟩ := hstop
      cases htr
      have hpm : pending m.pc = none := hmPc ▸ hlast
      have hmMatch := ((Sim.a64_fused_match_boundary hpm).mp hm).2
      exact ⟨(hmMatch.regs 0 (by unfold Sim.A64Reg; decide)).trans hm42, rfl⟩)
    (fun _ _ _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)

/-- Concrete x86-64 witness for the **validation-failure safe fallback branch**
(`valid = false`) of `opt.opt_result` (`driver_result_fallback_invalid_eval`) on
real 104-byte `identityBeamBytes` (zero `decodeOk` hypotheses!). -/
theorem example_opt_driver_fallback_invalid_to_x86 :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := drvSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 42)
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi identityRuntime (x86RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime
            (optimizePrograms [] multiPassFullSsa) drvLayout))
        (native : EventState Sim.X86St Unit),
      encode.x86_64.emit_ops e0 exampleOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS exampleOps.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage identityBeamBytes original ∧
      identityCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage identityBeamBytes identityRuntime
          (State.initial sourceEntry identityProcess identityCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite identityLinkage identityBeamBytes identityRuntime
            (State.initial sourceEntry identityProcess identityCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep identityRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep identityRuntime
          (optimizePrograms [] multiPassFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, exampleOps.val[i]? = some op → Sim.FragX86 op := by
    intro i op h
    rw [example_ops_get h]
    simp [Sim.FragX86]
  exact beam_bytes_after_opt_driver_result_to_x86_charging
    (ProductionPipeline.cons bridgeToMultiPassStage (ProductionPipeline.nil _))
    driver_result_fallback_invalid_eval multiPassCoreSsa_lower afterMergeBlocks_lower multiPassCoreSsa_lower
    (fun h => by rcases h with h | ⟨_, h⟩ <;> cases h)
    (ProductionPipeline.nil _) [] identityLinkage identityBeamBytes identityRuntime trivial
    concreteIdentityBeamModule identityBeamBytes_decode
    ⟨concreteIdentityFullBeam, concreteIdentityBeamModule_representable⟩
    identityBeamBytes_decodeToFullSsa_concrete
    e0 exampleOps 0#u32 0#usize 0#u32 hf example_labels
    (by change 10 < U32.max; scalar_tac) (by decide)
    (drvSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 42)) positiveCosts drvLayout
    identityCall identityProcess fallbackTarget_linked fallbackTarget_validCall fallbackTarget_entry
    fallbackMachOpSelection.toCharging exampleMachine rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun addr m₀ m₁ _ cpu tr w₁ _ hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hm1Eq, _, _, _, _⟩ := hgrp
      change m₁ = exampleMachine at hm1Eq
      have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
      rcases hrep with ⟨rfl, _, h0, hw⟩ | ⟨rfl, _, h42, _⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        exact Or.inl ⟨rfl, hm1Pc, hreg.symm.trans h0, hw⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        have hm1r : m₁.regs 0 = 0 := by rw [hm1Eq]; rfl
        have hEq : (0 : BitVec 64) = 42 := by rw [← hm1r, ← hreg, h42]
        exact ((by decide : (0 : BitVec 64) ≠ 42) hEq).elim)
    (fun addr m₀ m₁ cpu tr fin w hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      rcases hrep with ⟨rfl, _, h0, _⟩ | ⟨rfl, _, _, _⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        have hEq : (0 : BitVec 64) = 42 := by rw [← h0, hreg, hm1r]
        exact ((by decide : (0 : BitVec 64) ≠ 42) hEq).elim
      · exact Or.inr ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun addr m cpu w v hm hstop => by
      obtain ⟨_, hm42, _, htr, _⟩ := hstop
      cases htr
      exact ⟨(hm.2.regs 0 (by decide)).trans hm42, rfl⟩)
    (fun _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)

/-- Concrete AArch64 witness for the **explicit `fell_back = true` safe fallback
branch** of `opt.opt_result` (`driver_result_fallback_flag_eval`) on real
104-byte `identityBeamBytes` (zero `decodeOk` hypotheses!). -/
theorem example_opt_driver_fallback_flag_to_a64 :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := drvSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 42)
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi identityRuntime (a64RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime
            (optimizePrograms [] multiPassFullSsa) drvLayout))
        (native : EventState Sim.A64St Unit),
      encode.aarch64.emit_ops e0 exampleOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending exampleOps.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS exampleOps.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage identityBeamBytes original ∧
      identityCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage identityBeamBytes identityRuntime
          (State.initial sourceEntry identityProcess identityCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite identityLinkage identityBeamBytes identityRuntime
            (State.initial sourceEntry identityProcess identityCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep identityRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep identityRuntime
          (optimizePrograms [] multiPassFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, exampleOps.val[i]? = some op → Sim.FragA64 op := by
    intro i op h
    rw [example_ops_get h]
    change Sim.A64Reg 0
    unfold Sim.A64Reg
    decide
  exact beam_bytes_after_opt_driver_result_to_a64_charging
    (ProductionPipeline.cons bridgeToMultiPassStage (ProductionPipeline.nil _))
    driver_result_fallback_flag_eval multiPassCoreSsa_lower afterMergeBlocks_lower multiPassCoreSsa_lower
    (fun h => by rcases h with h | ⟨h, _⟩ <;> cases h)
    (ProductionPipeline.nil _) [] identityLinkage identityBeamBytes identityRuntime trivial
    concreteIdentityBeamModule identityBeamBytes_decode
    ⟨concreteIdentityFullBeam, concreteIdentityBeamModule_representable⟩
    identityBeamBytes_decodeToFullSsa_concrete
    e0 exampleOps 0#u32 0#usize 0#u32 hf example_labels
    (by change 20 < U32.max; scalar_tac) (by decide)
    (drvSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 42)) positiveCosts drvLayout
    identityCall identityProcess fallbackTarget_linked fallbackTarget_validCall fallbackTarget_entry
    fallbackMachOpSelection.toCharging exampleMachine rfl rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun addr pending m₀ m₁ _ cpu tr w₁ _ hfirst hlast hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hm1Eq, _, _, _, _⟩ := hgrp
      change m₁ = exampleMachine at hm1Eq
      have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
      have hpm1 : pending m₁.pc = none := hm1Pc ▸ hfirst
      have hm1Match := ((Sim.a64_fused_match_boundary hpm1).mp hm₁).2
      rcases hrep with ⟨rfl, hm0Pc, h0, hw⟩ | ⟨rfl, hm0Pc, h42, _⟩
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
        have hEq : (0 : BitVec 64) = 42 := by rw [← hm1r, ← hreg, h42]
        exact ((by decide : (0 : BitVec 64) ≠ 42) hEq).elim)
    (fun addr pending m₀ m₁ cpu tr fin w hfirst hlast hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      have hpm1 : pending m₁.pc = none := hm1Pc ▸ hlast
      have hm1Match := ((Sim.a64_fused_match_boundary hpm1).mp hm₁).2
      rcases hrep with ⟨rfl, hm0Pc, h0, _⟩ | ⟨rfl, hm0Pc, h42, _⟩
      · have hpm0 : pending m₀.pc = none := hm0Pc ▸ hfirst
        have hm0Match := ((Sim.a64_fused_match_boundary hpm0).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide),
            hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        have hEq : (0 : BitVec 64) = 42 := by rw [← h0, hreg, hm1r]
        exact ((by decide : (0 : BitVec 64) ≠ 42) hEq).elim
      · exact Or.inr ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun addr pending m cpu w v hlast hm hstop => by
      obtain ⟨hmPc, hm42, _, htr, _⟩ := hstop
      cases htr
      have hpm : pending m.pc = none := hmPc ▸ hlast
      have hmMatch := ((Sim.a64_fused_match_boundary hpm).mp hm).2
      exact ⟨(hmMatch.regs 0 (by unfold Sim.A64Reg; decide)).trans hm42, rfl⟩)
    (fun _ _ _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)

/-- Concrete x86-64 witness for the **explicit `fell_back = true` safe fallback
branch** of `opt.opt_result` (`driver_result_fallback_flag_eval`) on real
104-byte `identityBeamBytes` (zero `decodeOk` hypotheses!). -/
theorem example_opt_driver_fallback_flag_to_x86 :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := drvSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 42)
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi identityRuntime (x86RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime
            (optimizePrograms [] multiPassFullSsa) drvLayout))
        (native : EventState Sim.X86St Unit),
      encode.x86_64.emit_ops e0 exampleOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS exampleOps.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage identityBeamBytes original ∧
      identityCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage identityBeamBytes identityRuntime
          (State.initial sourceEntry identityProcess identityCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite identityLinkage identityBeamBytes identityRuntime
            (State.initial sourceEntry identityProcess identityCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep identityRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep identityRuntime
          (optimizePrograms [] multiPassFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, exampleOps.val[i]? = some op → Sim.FragX86 op := by
    intro i op h
    rw [example_ops_get h]
    simp [Sim.FragX86]
  exact beam_bytes_after_opt_driver_result_to_x86_charging
    (ProductionPipeline.cons bridgeToMultiPassStage (ProductionPipeline.nil _))
    driver_result_fallback_flag_eval multiPassCoreSsa_lower afterMergeBlocks_lower multiPassCoreSsa_lower
    (fun h => by rcases h with h | ⟨h, _⟩ <;> cases h)
    (ProductionPipeline.nil _) [] identityLinkage identityBeamBytes identityRuntime trivial
    concreteIdentityBeamModule identityBeamBytes_decode
    ⟨concreteIdentityFullBeam, concreteIdentityBeamModule_representable⟩
    identityBeamBytes_decodeToFullSsa_concrete
    e0 exampleOps 0#u32 0#usize 0#u32 hf example_labels
    (by change 10 < U32.max; scalar_tac) (by decide)
    (drvSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 42)) positiveCosts drvLayout
    identityCall identityProcess fallbackTarget_linked fallbackTarget_validCall fallbackTarget_entry
    fallbackMachOpSelection.toCharging exampleMachine rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun addr m₀ m₁ _ cpu tr w₁ _ hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hm1Eq, _, _, _, _⟩ := hgrp
      change m₁ = exampleMachine at hm1Eq
      have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
      rcases hrep with ⟨rfl, _, h0, hw⟩ | ⟨rfl, _, h42, _⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        exact Or.inl ⟨rfl, hm1Pc, hreg.symm.trans h0, hw⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        have hm1r : m₁.regs 0 = 0 := by rw [hm1Eq]; rfl
        have hEq : (0 : BitVec 64) = 42 := by rw [← hm1r, ← hreg, h42]
        exact ((by decide : (0 : BitVec 64) ≠ 42) hEq).elim)
    (fun addr m₀ m₁ cpu tr fin w hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      rcases hrep with ⟨rfl, _, h0, _⟩ | ⟨rfl, _, _, _⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        have hEq : (0 : BitVec 64) = 42 := by rw [← h0, hreg, hm1r]
        exact ((by decide : (0 : BitVec 64) ≠ 42) hEq).elim
      · exact Or.inr ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun addr m cpu w v hm hstop => by
      obtain ⟨_, hm42, _, htr, _⟩ := hstop
      cases htr
      exact ⟨(hm.2.regs 0 (by decide)).trans hm42, rfl⟩)
    (fun _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)

end BeamcProofs.Opt.FullPassSound.ProductionDriverStages
