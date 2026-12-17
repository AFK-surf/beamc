import BeamcProofs.Opt.FullPassSound.Fold.InstalledActivation
import BeamcProofs.Opt.FullPassSound.Fold.LiveRows
import BeamcProofs.Opt.FullPassSound.Fold.RederiveReference
import BeamcProofs.Opt.FullPassSound.Gvn.ModuleLayout

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn

variable {core : ssa.SsaProgram} {facts : opt.facts.Facts} {program : Program}
  {runtime : Runtime World}

/-- The source history and the fact checker's live frame must refer to
the same interval in the production module layout. -/
theorem InstalledActivation.same_interval {state : State World}
    (active : InstalledActivation core facts runtime program state)
    {f : ssa.SsaFunction} {base : Nat} {code : ReferenceFunctionCode program f base}
    {process : Process World} {args : List FullVal} {callers : List Continuation}
    (placed : InstalledCodePlacement core f base)
    (history : ReachableReferenceRun code.cfg runtime program process args callers state) :
    active.fn = f ∧ active.base = base := by
  have currentModule : state.currentModule = active.fn.mod_atom.val :=
    active.history.run.functionRun.inModule
  have sourceModule : state.currentModule = f.mod_atom.val := history.run.functionRun.inModule
  have currentPc := active.history.run.functionRun.inFunction active.code.closed
  change active.base ≤ state.frame.point.pc ∧
    state.frame.point.pc < active.base + active.code.compiled.size at currentPc
  rw [← active.code.end_pc] at currentPc
  have sourcePc := history.run.functionRun.inFunction code.closed
  change base ≤ state.frame.point.pc ∧ state.frame.point.pc < base + code.compiled.size at sourcePc
  rw [← code.end_pc] at sourcePc
  exact active.placed.unique_at_pc placed (currentModule.symm.trans sourceModule) currentPc sourcePc

theorem installed_reference_value_facts
    {fi : Usize} {f : ssa.SsaFunction} {base : Nat} {code : ReferenceFunctionCode program f base}
    (atFunction : core.functions.val[fi.val]? = some f)
    (placed : InstalledCodePlacement core f base)
    (resolver : code.resolve = fun _ => none) (link : code.link = CoreToFullSsa.programLink (funIndex := none) core)
    (indexed : ∀ {index : Nat} {fn : ssa.SsaFunction}, core.functions.val[index]? = some fn → fn.id.val = index)
    (sound : ∀ {state}, ProgramReachable runtime program state →
      Nonempty (InstalledActivation core facts runtime program state)) :
    ValueFacts (ReferenceSlotValues code runtime fi) facts.vals := by
  intro function index row fact value stored claim realized
  obtain ⟨rfl, id, process, args, callers, state, rfl, reached, history, scope, read⟩ := realized
  obtain ⟨active⟩ := sound reached
  obtain ⟨sameFunction, sameBase⟩ := active.same_interval placed history
  subst f
  subst base
  have sameCode := ReferenceFunctionCode.eq_of_link (active.codeResolve.trans resolver.symm)
    (active.codeLink.trans link.symm)
  subst code
  have sameIndex := (indexed active.source).symm.trans (indexed atFunction)
  have activeAt := active.stored
  rw [sameIndex] at activeAt
  have sameTable := Option.some.inj (stored.symm.trans activeAt)
  cases sameTable
  have certified := active.known scope read
  simpa only [FactsCheckProofs.getP, FactsCheckProofs.deref_val, List.getD_eq_getElem?_getD,
    claim, Option.getD_some] using certified

theorem installed_reference_return_facts
    {fi : Usize} {f : ssa.SsaFunction} {base : Nat} {code : ReferenceFunctionCode program f base}
    (placed : InstalledCodePlacement core f base)
    (resolver : code.resolve = fun _ => none) (link : code.link = CoreToFullSsa.programLink (funIndex := none) core)
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (sound : ∀ {state}, ProgramReachable runtime program state →
      Nonempty (InstalledActivation core facts runtime program state)) :
    CallDestinationFacts code runtime fi facts.rets := by
  intro row column block dsts args callee fail index dst value atRow atCall found realized
  obtain ⟨_, id, process, parameters, callers, state, equal, reached, history, scope, read⟩ := realized
  cases UScalar.eq_of_val_eq equal
  obtain ⟨active⟩ := sound reached
  obtain ⟨sameFunction, sameBase⟩ := active.same_interval placed history
  subst f
  subst base
  have sameCode := ReferenceFunctionCode.eq_of_link (active.codeResolve.trans resolver.symm)
    (active.codeLink.trans link.symm)
  subst code
  exact active.returned verified fits atRow atCall found scope read

theorem LinkedFold.live_of_installed_activations
    {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts} {useExec : Bool}
    {run : FoldExecution input output fi initial final useExec} {source target : Program}
    (linked : LinkedFold run source target) {runtime : Runtime World} {round : opt.facts.Facts}
    (installed : StableInstalledFacts input round) (execSame : initial.exec = round.exec)
    (rowsFit : linked.edit.original.blocks.val.length ≤ 2 ^ 32)
    (indexed : ∀ {index : Nat} {fn : ssa.SsaFunction}, input.functions.val[index]? = some fn → fn.id.val = index)
    (sound : ∀ {state}, ProgramReachable runtime source state →
      Nonempty (InstalledActivation input round runtime source state)) :
    FoldLiveRows linked runtime := by
  intro state process args row block column reached history rowAt pc inside
  obtain ⟨active⟩ := sound reached
  obtain ⟨sameFunction, sameBase⟩ :=
    active.same_interval linked.edit.selected_locations.1 history
  have sourceAt := indexed linked.edit.sourceAt
  have sameIndex : active.fi.val = fi.val := (indexed active.source).symm.trans
    ((congrArg (fun f : ssa.SsaFunction => f.id.val) sameFunction).trans sourceAt)
  have fits := (List.getElem?_eq_some_iff.mp rowAt).1.trans_le rowsFit
  let id : U32 := UScalar.ofNatCore row.val (by
    simpa only [UScalarTy.U32_numBits_eq] using fits)
  have number : id.val = row.val := UScalar.ofNatCore_val_eq ..
  let point : Licm.SourcePoint active.fn :=
    ⟨id, block, by rw [sameFunction, number]; exact rowAt, column, inside⟩
  have address : point.pc active.base = state.frame.point.pc := by
    simpa only [Licm.SourcePoint.pc, point, number, sameFunction, sameBase] using pc.symm
  obtain ⟨bits, stored, marked⟩ := active.executable_row installed address
  apply Or.inr
  refine ⟨bits, ?_, ?_⟩
  · rw [(production_rederive_tables run.refined).2.1, execSame, ← sameIndex]
    exact stored
  · rw [InterfProofs.contains_eq]
    simpa only [point, number] using congrArg (@Result.ok Bool) marked

end BeamcProofs.Opt.FullPassSound.Fold
