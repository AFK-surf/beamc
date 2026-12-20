import BeamcProofs.Opt.Extracted.FactRows
import BeamcProofs.Opt.Extracted.FactRuntime
import BeamcProofs.Opt.FullPassSound.Fold.InstalledMachine
import BeamcProofs.Opt.FullPassSound.Fold.InstalledReads

namespace BeamcProofs.Opt.Extracted.FactSoundness

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Opt.FactsCheckProofs (BlockOK CallsOK Exec)
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcCore.Opt.NothrowProofs (cast_val)
open BeamcProofs.Ssa (cast_usize)
open BeamcProofs.Opt.FullPassSound (ProgramReachable)
open BeamcProofs.Opt.FullPassSound.Fold
open BeamcProofs.Opt.FullPassSound.Gvn
open Spec FullMachine FullSsa Extracted

private theorem live_with_exec {p : ssa.SsaProgram} {before after : opt.facts.Facts}
    {fi : Nat} (same : before.exec = after.exec) (live : FactLive p before fi) :
    FactLive p after fi := by
  induction live with
  | root inside root => exact .root inside root
  | direct _ located atRow exec call inside ih =>
    exact .direct ih located atRow (by simpa only [Exec, ← same] using exec) call inside
  | tail _ located atRow exec call inside ih =>
    exact .tail ih located atRow (by simpa only [Exec, ← same] using exec) call inside

/-- The exhausted production table is an installed semantic certificate.
The cleanup changes only value claims and keeps the return and executor rows. -/
theorem installed_checker_facts {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness}
    {facts : opt.facts.Facts} (bounds : FactReadScope.IndexBounds p)
    (structural : opt.wf.check_program p = ok (.Ok ()))
    (checked : opt.facts.check p w = ok facts) :
    ∃ run : opt.facts.CheckRun, CheckerRun p w run facts ∧
      StableInstalledFacts p run.facts ∧ facts.exec = run.facts.exec ∧ facts.accepted = run.facts.accepted ∧
      facts.rets = run.facts.rets ∧ FactValidation.WeakenedValues run.facts facts := by
  obtain ⟨run, actual, stable, definitions, defaults, executable, acceptedEq, execEq, retsEq, weak, _⟩ :=
    before_cleanup bounds.functions checked
  have rows := FactRows.checker_rows bounds.functions actual
  have covers {fi : Usize} {f : ssa.SsaFunction} (live : FactLive p run.facts fi.val)
      (located : p.functions.val[fi.val]? = some f) :
      ∃ defs : alloc.vec.Vec opt.cfg.DefSite, run.defs_all.val[fi.val]? = some defs ∧
        opt.cfg.def_sites f = ok defs ∧
        ∀ {row : Nat} {block : ssa.SsaBlock}, f.blocks.val[row]? = some block →
          Exec run.facts fi.val row →
          CallsOK p fi.val block run.facts ∧
          (bmem run.facts.accepted fi.val = true → BlockOK p fi.val block defs.deref run.facts) := by
    have inside := (List.getElem?_eq_some_iff.mp located).1
    let id := UScalar.cast .U32 fi
    have idValue : id.val = fi.val := cast_val .U32 fi (inside.le.trans bounds.functions)
    have viaChecker : bmem run.live id.val = true := by
      rw [idValue]
      exact live_sound bounds structural actual fi.val (live_with_exec execEq.symm live)
    have index : UScalar.cast .Usize id = fi :=
      UScalar.eq_of_val_eq ((cast_usize id).trans idValue)
    obtain ⟨defs, defAt, exactDef⟩ := definitions fi f inside located
    obtain ⟨foundDefs, rowAt, fn, fnAt, blocks⟩ := stable id viaChecker
    rw [idValue, defAt] at rowAt
    cases (Option.some.inj rowAt).symm
    rw [index, located] at fnAt
    cases (Option.some.inj fnAt).symm
    refine ⟨defs, defAt, exactDef, ?_⟩
    intro row block atRow seen
    obtain ⟨valid, same⟩ := List.getElem?_eq_some_iff.mp atRow
    have localChecked := blocks row valid (by simpa only [index] using seen)
    simpa only [index, same] using localChecked
  refine ⟨run, actual, ?_, execEq, acceptedEq, retsEq, weak⟩
  refine ⟨?_, ?_, rows.ranges.1, rows.ranges.2, rows.value_row, ?_, ?_, ?_⟩
  · intro m n arity id f entry declared located start slot member
    exact (FactRootParameters.checker_root_parameters bounds.functions actual
      (.exported declared) located start slot member).1
  · intro creator f block entry dst free source body declaration located start slot member
    exact (FactRootParameters.checker_root_parameters bounds.functions actual
      (.closure source body declaration) located start slot member).1
  · intro fi f table located stored rejected
    exact ⟨defaults fi rejected table stored, rows.rejected located rejected⟩
  · intro fi f table live located stored accepted
    have inside := (List.getElem?_eq_some_iff.mp located).1
    obtain ⟨defs, defsAt, exactDef, localChecked⟩ := covers live located
    obtain ⟨sites, sitesAt, bits, bitsAt, walked⟩ := executable fi.val f inside located accepted
    cases Option.some.inj (sitesAt.symm.trans defsAt)
    rcases walked with ⟨empty, _⟩ | ⟨actualTable, tableAt, walked⟩
    · obtain ⟨entry, start, _⟩ := (WellFormed.program_function_checks structural located).entry
      have nonempty := (List.getElem?_eq_some_iff.mp start).1
      omega
    · cases Option.some.inj (tableAt.symm.trans stored)
      exact ⟨defs, ⟨⟨located, stored, exactDef, accepted, bits, bitsAt,
        fun row => bmem bits row = true, walked, fun _ => Iff.rfl,
        fun fact hf => let ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hf; rows.ranges.1 stored hidx,
        fun {_ _} atRow exec => (localChecked atRow exec).2 accepted⟩⟩⟩
  · intro fi f row block live located atRow exec
    obtain ⟨_, _, _, localChecked⟩ := covers live located
    exact (localChecked atRow exec).1

variable {World : Type} {program : Program} {runtime : Runtime World}

/-- Remaining reference-model obligations describe the machine encoding,
transfer representation, and external BIFs. Direct-call results are
established by the stack proof. -/
structure RuntimeReplayInputs (p : ssa.SsaProgram) (w : Slice witness.FuncFactsWitness)
    (facts : opt.facts.Facts) (runtime : Runtime World) (program : Program) : Prop where
  verified : ∀ {fi : Usize} {f}, p.functions.val[fi.val]? = some f → ssa.verify.verify_code f = ok 0#u8
  edges : ∀ {fi : Usize} {f}, p.functions.val[fi.val]? = some f →
    ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32
  transfers : ∀ {fi : Usize} {f base} {code : ReferenceFunctionCode program f base},
    p.functions.val[fi.val]? = some f → ReferenceTransferInput code runtime fi p
  builtins : ∀ {fi : Usize} {f base} {code : ReferenceFunctionCode program f base},
    p.functions.val[fi.val]? = some f → BifDestinationFacts code runtime fi
  /-- No export of the program is `erlang:apply/2,3` to the runtime (a program's `erlang:apply/2,3`
  export is shadowed since #1649: `source_export_not_apply`, `core_exports_not_shadowed`). -/
  calleesNotApply : BeamcProofs.Opt.FullPassSound.Fold.CalleesNotApply runtime p
  float : ∀ {run : opt.facts.CheckRun} {fi : Usize} {f base} {code : ReferenceFunctionCode program f base}
    {table : alloc.vec.Vec witness.ValFact}, CheckerRun p w run facts →
    p.functions.val[fi.val]? = some f → run.facts.vals.val[fi.val]? = some table →
    ∀ {row column : Nat} {block : ssa.SsaBlock} {dsts args fail},
      f.blocks.val[row]? = some block →
      block.instrs.val[column]? = some (.Prim dsts (.TypeTest .Float) args fail) →
      FloatTestOperandIsBoxed code runtime row column args table

theorem RuntimeReplayInputs.installed_checks {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness}
    {facts : opt.facts.Facts} {run : opt.facts.CheckRun}
    (checks : RuntimeReplayInputs p w facts runtime program)
    (bounds : FactReadScope.IndexBounds p) (structural : opt.wf.check_program p = ok (.Ok ()))
    (trace : CheckerRun p w run facts) {state : State World}
    (active : InstalledActivation p run.facts runtime program state) : InstalledReplayChecks active := by
  have checkedFunction := WellFormed.program_function_checks structural active.source
  obtain ⟨_, graph, _, _, _, _, _, builtGraph, _⟩ := checkedFunction.definitions
  exact ⟨checks.verified active.source, bounds.instructions _ (List.mem_of_getElem? active.source),
    (production_block_count_fits builtGraph).le, checks.edges active.source,
    checks.transfers active.source, checks.builtins active.source, checks.calleesNotApply,
    fun atRow atInstruction => checks.float trace active.source active.stored atRow atInstruction⟩

/-- Every reachable machine state carries a checked active frame and every
suspended continuation, using the same production fact table throughout. -/
theorem runtime_stack_sound {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness}
    {facts : opt.facts.Facts} {external : Exports} (bounds : FactReadScope.IndexBounds p)
    (structural : opt.wf.check_program p = ok (.Ok ())) (checked : opt.facts.check p w = ok facts)
    (built : CoreToFullSsa.program (funIndex := none) p external = some program) (closed : FoldExternalEntries p external)
    (checks : RuntimeReplayInputs p w facts runtime program) :
    ∃ run : opt.facts.CheckRun, CheckerRun p w run facts ∧
      StableInstalledFacts p run.facts ∧ facts.exec = run.facts.exec ∧ facts.accepted = run.facts.accepted ∧
      facts.rets = run.facts.rets ∧ FactValidation.WeakenedValues run.facts facts ∧
      ∀ {state}, ProgramReachable runtime program state →
        Nonempty (InstalledExecution p run.facts runtime program state) := by
  obtain ⟨run, trace, installed, exec, accepted, rets, weak⟩ :=
    installed_checker_facts bounds structural checked
  refine ⟨run, trace, installed, exec, accepted, rets, weak, ?_⟩
  intro state reached
  refine installed_execution_reachable built closed (program_function_indices bounds structural) installed ?_ reached
  intro state active
  exact checks.installed_checks bounds structural trace active

private theorem weaken_slot_values {realized : Nat → Nat → FullVal → Prop}
    {before after : opt.facts.Facts} (weak : FactValidation.WeakenedValues before after)
    (known : ValueFacts realized before.vals) : ValueFacts realized after.vals := by
  intro fn index row fact value stored claim observed
  have current : FactValidation.valueClaim after.vals fn index = some fact := by
    simp only [FactValidation.valueClaim, stored, Option.bind_some, claim]
  rcases weak.2 fn index with same | any
  · rw [current] at same
    unfold FactValidation.valueClaim at same
    cases atRow : before.vals.val[fn]? with
    | none => simp [atRow] at same
    | some previous =>
      have found : previous.val[index]? = some fact := by
        simpa only [atRow, Option.bind_some] using same.symm
      exact known atRow found observed
  · cases Option.some.inj (current.symm.trans any)
    trivial

/-- Checked return destinations and scoped value facts hold across all
reachable activations of a linked function, including internal callees.
Final value cleanup only weakens these facts. -/
theorem runtime_program_facts {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness}
    {facts : opt.facts.Facts} {external : Exports} (bounds : FactReadScope.IndexBounds p)
    (structural : opt.wf.check_program p = ok (.Ok ())) (checked : opt.facts.check p w = ok facts)
    (built : CoreToFullSsa.program (funIndex := none) p external = some program) (closed : FoldExternalEntries p external)
    (checks : RuntimeReplayInputs p w facts runtime program)
    {fi : Usize} {f : ssa.SsaFunction} {base : Nat} {code : ReferenceFunctionCode program f base}
    (found : p.functions.val[fi.val]? = some f)
    (placed : InstalledCodePlacement p f base) (resolver : code.resolve = fun _ => none)
    (link : code.link = CoreToFullSsa.programLink (funIndex := none) p) :
    CallDestinationFacts code runtime fi facts.rets ∧
      ValueFacts (ReferenceSlotValues code runtime fi) facts.vals := by
  obtain ⟨run, _, _, _, _, rets, weak, stack⟩ :=
    runtime_stack_sound bounds structural checked built closed checks
  have active {state} (reached : ProgramReachable runtime program state) :
      Nonempty (InstalledActivation p run.facts runtime program state) := by
    obtain ⟨execution⟩ := stack reached
    exact ⟨execution.active⟩
  constructor
  · rw [rets]
    exact installed_reference_return_facts placed resolver link (checks.verified found)
      (bounds.instructions f (List.mem_of_getElem? found)) active
  · apply weaken_slot_values weak
    exact installed_reference_value_facts found placed resolver link (program_function_indices bounds structural) active

end BeamcProofs.Opt.Extracted.FactSoundness
