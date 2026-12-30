import BeamcProofs.Opt.FullPassSound.Fold.InstalledInvocation
import BeamcProofs.Opt.FullPassSound.Licm.ReferenceUnblocked

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn

variable {core : ssa.SsaProgram} {facts : opt.facts.Facts} {program : Program}
  {runtime : Runtime World}

private theorem InstalledExecution.invoke_native {external : Exports} {before after : State World}
    {trace : Trace} {term : Term} {mode : CallMode}
    (execution : InstalledExecution core facts runtime program before)
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (installed : StableInstalledFacts core facts) (checks : InstalledReplayChecks execution.active)
    (reached : ProgramReachable runtime program before)
    (read : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (modeAt : controlCallMode term = some mode) (native : NativeDirectTerm term)
    (taken : step runtime program before = .next trace after) :
    Nonempty (InstalledExecution core facts runtime program after) := by
  have takes : execTerm runtime program before term = .next trace after := by
    simpa only [step, read, exec] using taken
  cases execution.active.call_site checks.rows read modeAt with
  | direct atPc atCall compiled =>
    exact execution.direct_instruction built indexed installed checks atPc atCall compiled reached read takes
  | directTail atPc atEnd atCall compiled _ =>
    exact execution.direct_tail built indexed installed checks atPc atEnd atCall compiled takes
  | @saving site _ _ atPc atCall dynamic _ =>
    obtain ⟨lowered, loaded, compiled⟩ := execution.active.code.instruction_at site.atRow atCall
    have moduleAt : before.currentModule = execution.active.fn.mod_atom.val :=
      execution.active.history.run.functionRun.inModule
    change (program.blocks execution.active.fn.mod_atom.val)[site.pc execution.active.base]? = some lowered at loaded
    rw [← moduleAt, atPc] at loaded
    cases Option.some.inj (loaded.symm.trans read)
    obtain ⟨dsts, callee, args, fail, isDirect⟩ := (instruction_control compiled).2 native
    exact (dynamic dsts callee args fail isDirect).elim
  | dynamicTail _ _ dynamic compiled _ =>
    exact (dynamic.not_native_direct compiled native).elim

/-- Each successful source transition preserves checked facts in the
active frame and in every suspended caller. -/
theorem InstalledExecution.step {external : Exports} {before after : State World} {trace : Trace}
    (execution : InstalledExecution core facts runtime program before)
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (closed : FoldExternalEntries core external)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (installed : StableInstalledFacts core facts) (checks : InstalledReplayChecks execution.active)
    (reached : ProgramReachable runtime program before)
    (taken : FullSsa.step runtime program before = .next trace after) :
    Nonempty (InstalledExecution core facts runtime program after) := by
  have transition := reference_transition_next built reached taken
  cases transition with
  | localStep stepped => exact execution.local_step built checks reached stepped
  | @direct term _ _ mode _ read origin _ _ =>
    obtain ⟨modeAt, native⟩ : controlCallMode term = some mode ∧ NativeDirectTerm term := by
      rcases origin with rfl | ⟨_, rfl, _⟩
      all_goals exact ⟨rfl, True.intro⟩
    exact execution.invoke_native built indexed installed checks reached read modeAt native taken
  | @importCall modAtom funAtom args mode values read operands invoked =>
    have length := (List.mapM_eq_some_iff_forall₂.mp operands).length_eq
    have actual := installed_export_invocation (facts := facts) (term := .callImport modAtom funAtom args mode)
      built closed indexed installed (fun pc found => by
      intro m n input callMode shape
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Term.callImport.inj shape
      rw [length, found]
      intro _ impossible
      cases impossible) (fun isApp => by
      intro m n input callMode shape notApp
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Term.callImport.inj shape
      rw [length, isApp] at notApp
      cases notApp) invoked
    exact execution.invoke built indexed installed checks reached read rfl actual taken
  | @closureCall closure args mode _ _ read _ _ invoked =>
    have actual := installed_closure_invocation (facts := facts) (term := .callClosure closure args mode)
      built closed indexed installed (by
      intro _ _ _ _ impossible
      cases impossible) invoked
    exact execution.invoke built indexed installed checks reached read rfl actual taken
  | @applyCall m n args mode _ _ _ read _ _ _ invoked =>
    have actual := installed_export_invocation (facts := facts) (term := .callApply m n args mode)
      built closed indexed installed (fun _ _ => by
      intro _ _ _ _ impossible
      cases impossible) (fun _ => by
      intro _ _ _ _ impossible
      cases impossible) invoked
    exact execution.invoke built indexed installed checks reached read rfl actual taken
  | returned read shape reads returned =>
    exact execution.returned installed checks read shape reads returned (.next reached taken)

/-- The global invariant starts only at genuine exports and follows the
actual machine, including its return continuations. -/
theorem installed_execution_reachable {external : Exports} {state : State World}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (closed : FoldExternalEntries core external)
    (indexed : ∀ {index : Nat} {f : ssa.SsaFunction}, core.functions.val[index]? = some f → f.id.val = index)
    (installed : StableInstalledFacts core facts)
    (checks : ∀ {s : State World} (active : InstalledActivation core facts runtime program s), InstalledReplayChecks active)
    (reached : ProgramReachable runtime program state) :
    Nonempty (InstalledExecution core facts runtime program state) := by
  induction reached with
  | entry _ _ _ _ entered => exact InstalledExecution.root built closed indexed installed entered
  | next beforeReached taken ih =>
    obtain ⟨running⟩ := ih
    exact running.step built closed indexed installed (checks running.active) beforeReached taken
  | blocked _ taken _ => exact (Licm.reference_step_unblocked built taken).elim

end BeamcProofs.Opt.FullPassSound.Fold
