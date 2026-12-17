import BeamcProofs.Opt.Extracted.RemoveUnreachableBodyStep
import BeamcProofs.Opt.Extracted.RemoveUnreachableExtStep
import BeamcProofs.Opt.Extracted.VerifyValueBounds
import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.FullPassSound.All12.AutoBoundary
import BeamcProofs.Opt.FullPassSound.All12.MatchStepHop
import BeamcProofs.Opt.FullPassSound.All12.ProductionStage

namespace BeamcProofs.Opt.Extracted.RemoveUnreachableConcrete

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound

/-- The simulation runs target steps in lockstep across retained blocks and
the unchanged functions whose PCs shifted after compaction. -/
theorem RuEnv.step_site {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {fi : Usize}
    {f f' : ssa.SsaFunction} {external : Exports} {source target : Program}
    {layout : RemoveUnreachable.Layout f f'} {hwf : RuProgramWf p fi external}
    {hfi : p.functions.val[fi.val]? = some f}
    {hq : q = { p with functions := p.functions.set fi f' }}
    {hs : CoreToFullSsa.program (funIndex := none) p external = some source}
    {ht : CoreToFullSsa.program (funIndex := none) q external = some target}
    (env : RuEnv layout hwf hfi hq hs ht) {s t : State World}
    (rel : env.RuRel s t) : RuEnv.RuStepResult runtime env s t := by
  obtain ⟨frame, stack, process⟩ := rel
  cases frame with
  | body b orig dense out pos reach row map atOut inRow sp tp regs hs ht cs ct =>
    exact env.ru_body_step runtime reach row map atOut inRow sp tp regs hs ht cs ct stack process
  | ext mod outside pc regs hs ht cs ct =>
    exact env.ru_ext_step runtime mod outside pc regs hs ht cs ct stack process

/-- Finite-outcome and infinite-trace refinement for the actual extracted
run and the two linked programs. -/
theorem core_refines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {fi : Usize} {f f' : ssa.SsaFunction}
    {external : Exports} {source target : Program}
    (hwf : RuProgramWf p fi external)
    (atFn : p.functions.val[fi.val]? = some f)
    (replace : q = { p with functions := p.functions.set fi f' })
    (run : opt.rewrite.remove_unreachable f = ok f')
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) q external = some target)
    (call : ExportedCall) (process : Process World) {s t : Point}
    (hs : call.entry source = some s) (ht : call.entry target = some t) :
    ForwardRewrite.Refines runtime source target
        (State.initial s process call.args) (State.initial t process call.args) ∧
      InfiniteTraceRefinesAt (FullSsa.step runtime target) (FullSsa.step runtime source)
        (State.initial t process call.args) (State.initial s process call.args) := by
  rcases RemoveUnreachable.production_layout run with rfl | ⟨⟨layout⟩⟩
  · have same : q = p := set_same_function atFn replace
    rw [same] at targetLink
    cases Option.some.inj (sourceLink.symm.trans targetLink)
    cases Option.some.inj (hs.symm.trans ht)
    exact ⟨⟨fun _ hv => hv, fun fuel events _ done => ⟨fuel, events, done, rfl⟩⟩,
      InfiniteTraceRefines.refl _ _⟩
  · obtain ⟨info⟩ := layout_replaceInfo hwf atFn replace sourceLink targetLink layout
    let env : RuEnv layout hwf atFn replace sourceLink targetLink := .mkOfInfo info
    let start := State.initial s process call.args
    let finish := State.initial t process call.args
    have initial := env.ru_initial_rel call process hs ht
    have stepMatch : ∀ u v, ProgramSimulation.PairedReachable (FullSsa.step runtime source)
        (FullSsa.step runtime target) start finish u v → env.RuRel u v →
        ProgramSimulation.MatchStep (FullSsa.step runtime source) env.RuRel u
          (FullSsa.step runtime target v) :=
      fun _ _ _ rel => (env.step_site runtime rel).matched
    exact ⟨⟨ProgramSimulation.observable_trace_refines_paired runtime source target env.RuRel
        start finish initial stepMatch,
      fun _ _ _ done => NativeTco.matched_final_run stepMatch ⟨[], [], .refl _, .refl _, rfl⟩
        initial done⟩,
      infinite_refines_of_paired_stutter (rank := fun _ _ => 0) initial
        (fun _ _ _ rel {_ _} step => (env.step_site runtime rel).progress step)⟩

/-- The same lockstep relation, kept: a resumable hop between the entry states of every exported
call. The relation `RuRel` carries no reachability, and every target step (including a blocked
one and a stuck one) is matched by one source step. -/
theorem core_hop {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {fi : Usize} {f f' : ssa.SsaFunction}
    {external : Exports} {source target : Program}
    (hwf : RuProgramWf p fi external)
    (atFn : p.functions.val[fi.val]? = some f)
    (replace : q = { p with functions := p.functions.set fi f' })
    (run : opt.rewrite.remove_unreachable f = ok f')
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) q external = some target)
    (call : ExportedCall) (process : Process World) {s t : Point}
    (hs : call.entry source = some s) (ht : call.entry target = some t) :
    Top.SafeHop (FullSsa.step runtime target) (FullSsa.step runtime source)
      (State.initial t process call.args) (State.initial s process call.args) := by
  rcases RemoveUnreachable.production_layout run with rfl | ⟨⟨layout⟩⟩
  · have same : q = p := set_same_function atFn replace
    rw [same] at targetLink
    cases Option.some.inj (sourceLink.symm.trans targetLink)
    cases Option.some.inj (hs.symm.trans ht)
    exact safeHop_refl _ _
  · obtain ⟨info⟩ := layout_replaceInfo hwf atFn replace sourceLink targetLink layout
    let env : RuEnv layout hwf atFn replace sourceLink targetLink := .mkOfInfo info
    exact fun _ => ⟨ResumableHop.ofMatchStep env.RuRel (fun _ _ => 0)
      (fun rel => (env.step_site runtime rel).matched)
      (fun rel _ _ executed => (env.step_site runtime rel).progress executed)
      (fun {s _} rel stuck => ⟨0, [], s, .nil _, (env.step_site runtime rel).stuck stuck⟩)
      (env.ru_initial_rel call process hs ht)⟩

end BeamcProofs.Opt.Extracted.RemoveUnreachableConcrete

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.RemoveUnreachableConcrete

/-- The extracted run and static program conditions determine the stage
boundary, finite and infinite simulations, and preemption certificate. -/
theorem ProductionOptStage.ofRemoveUnreachableConcrete {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {f f' : ssa.SsaFunction}
    {external : Exports} {source target : Program}
    (run : opt.rewrite.remove_unreachable f = ok f')
    (atFn : p.functions.val[fi.val]? = some f)
    (replace : q = { p with functions := p.functions.set fi f' })
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) q external = some target)
    (wf : RuProgramWf p fi external) :
    ProductionOptStage contract source target :=
  .ofRefines (ru_stageBoundary wf atFn replace run sourceLink targetLink)
    (fun {_} runtime _ _ call process {_ _} _ ht hs =>
      (core_refines runtime wf atFn replace run sourceLink targetLink call process hs ht).1)
    (.ofCoreLowering targetLink fun {_} runtime _ _ call process {_ _} _ ht hs =>
      (core_refines runtime wf atFn replace run sourceLink targetLink call process hs ht).2)

theorem ProductionOptStageR.ofRemoveUnreachableConcrete {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {f f' : ssa.SsaFunction}
    {external : Exports} {source target : Program}
    (run : opt.rewrite.remove_unreachable f = ok f')
    (atFn : p.functions.val[fi.val]? = some f)
    (replace : q = { p with functions := p.functions.set fi f' })
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) q external = some target)
    (wf : RuProgramWf p fi external) :
    ProductionOptStageR contract source target :=
  ⟨.ofRemoveUnreachableConcrete run atFn replace sourceLink targetLink wf,
    fun {_} runtime _ _ call process {_ _} _ ht hs =>
      core_hop runtime wf atFn replace run sourceLink targetLink call process hs ht⟩

/-- `ofRemoveUnreachableConcrete` for a function accepted by the SSA verifier:
`ssa.verify.verify_code` bounds the block count and every instruction's value
ids, so only the program-level conditions remain. -/
theorem ProductionOptStageR.ofRemoveUnreachableVerified {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {f f' : ssa.SsaFunction}
    {external : Exports} {source target : Program}
    (run : opt.rewrite.remove_unreachable f = ok f')
    (atFn : p.functions.val[fi.val]? = some f)
    (replace : q = { p with functions := p.functions.set fi f' })
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) q external = some target)
    (verified : BeamcProofs.Opt.Preserve.VerifiedFacts f)
    (idMatchesIndex : ∀ (i : Nat) (g : ssa.SsaFunction), p.functions.val[i]? = some g → g.id.val = i)
    (externalNoMod : ∀ n a pc, external f.mod_atom.val n a = .function pc → False)
    (noDeadOnlyMakeFun : ∀ graph, opt.cfg.all_succs f = ok graph →
      ∀ idx n, (idx, n) ∈ f.blocks.val.flatMap TcoConcrete.blockMakeFuns →
        (∃ b blk, f.blocks.val[b]? = some blk ∧ Reaches graph b ∧
          ∃ m, (idx, m) ∈ TcoConcrete.blockMakeFuns blk) ∨
        ∃ (j : Nat) (g : ssa.SsaFunction), j ≠ fi.val ∧ p.functions.val[j]? = some g ∧
          ∃ m, (idx, m) ∈ g.blocks.val.flatMap TcoConcrete.blockMakeFuns) :
    ProductionOptStageR contract source target :=
  have same : ∀ {g}, p.functions.val[fi.val]? = some g → g = f := fun hg =>
    Option.some.inj (hg.symm.trans atFn)
  .ofRemoveUnreachableConcrete run atFn replace sourceLink targetLink
    { idMatchesIndex
      blocksBound := fun _ hg => by
        rw [same hg]
        have := verified.blocks
        scalar_tac
      instrBounds := fun _ b ins hg hb hins => by
        rw [same hg] at hb ⊢
        exact BeamcProofs.Opt.Preserve.instr_bounds_of_facts verified b ins hb hins
      externalNoMod := fun _ hg => by rw [same hg]; exact externalNoMod
      noDeadOnlyMakeFun := fun _ graph hg => by rw [same hg]; exact noDeadOnlyMakeFun graph }

theorem ProductionOptStage.ofRemoveUnreachableVerified {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {f f' : ssa.SsaFunction}
    {external : Exports} {source target : Program}
    (run : opt.rewrite.remove_unreachable f = ok f')
    (atFn : p.functions.val[fi.val]? = some f)
    (replace : q = { p with functions := p.functions.set fi f' })
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) q external = some target)
    (verified : BeamcProofs.Opt.Preserve.VerifiedFacts f)
    (idMatchesIndex : ∀ (i : Nat) (g : ssa.SsaFunction), p.functions.val[i]? = some g → g.id.val = i)
    (externalNoMod : ∀ n a pc, external f.mod_atom.val n a = .function pc → False)
    (noDeadOnlyMakeFun : ∀ graph, opt.cfg.all_succs f = ok graph →
      ∀ idx n, (idx, n) ∈ f.blocks.val.flatMap TcoConcrete.blockMakeFuns →
        (∃ b blk, f.blocks.val[b]? = some blk ∧ Reaches graph b ∧
          ∃ m, (idx, m) ∈ TcoConcrete.blockMakeFuns blk) ∨
        ∃ (j : Nat) (g : ssa.SsaFunction), j ≠ fi.val ∧ p.functions.val[j]? = some g ∧
          ∃ m, (idx, m) ∈ g.blocks.val.flatMap TcoConcrete.blockMakeFuns) :
    ProductionOptStage contract source target :=
  (ProductionOptStageR.ofRemoveUnreachableVerified run atFn replace sourceLink targetLink verified
    idMatchesIndex externalNoMod noDeadOnlyMakeFun).toProductionOptStage

end BeamcProofs.Opt.FullPassSound
