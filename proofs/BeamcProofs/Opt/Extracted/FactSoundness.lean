import BeamcProofs.Opt.Extracted.FactCheckMarks
import BeamcProofs.Opt.Extracted.FactExecRows
import BeamcProofs.Opt.Extracted.WellFormed

namespace BeamcProofs.Opt.Extracted.FactSoundness

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok vidx_ok)
open FactValidation (WeakenedValues finish_values_weaken ExecutableDefinition finish_cleanup_claims finish_preserves_executable_value valueClaim)
open FactRun (Checked)

def DefinitionRows (p : ssa.SsaProgram)
    (rows : alloc.vec.Vec (alloc.vec.Vec opt.cfg.DefSite)) (stop : Nat) : Prop :=
  ∀ (i : Usize) f, i.val < stop → p.functions.val[i.val]? = some f →
    ∃ defs, rows.val[i.val]? = some defs ∧ opt.cfg.def_sites f = ok defs

private theorem check_defs_rows {p : ssa.SsaProgram} {rows : alloc.vec.Vec (alloc.vec.Vec opt.cfg.DefSite)}
    (ran : opt.facts.check_loop1 p.atom_table p.functions p.exports p.literals p.on_load p.records
      (alloc.vec.Vec.len p.functions) 0#usize
      (alloc.vec.Vec.with_capacity _ (alloc.vec.Vec.len p.functions)) = ok rows) :
    DefinitionRows p rows p.functions.val.length := by
  unfold opt.facts.check_loop1 at ran
  refine loop_partial _
    (fun state : Usize × alloc.vec.Vec (alloc.vec.Vec opt.cfg.DefSite) =>
      state.2.val.length = state.1.val ∧ DefinitionRows p state.2 state.1.val)
    (fun result => DefinitionRows p result p.functions.val.length)
    ?_ _ ⟨by simp [alloc.vec.Vec.with_capacity], by intro i f inside; simp at inside⟩ _ ran
  rintro ⟨cursor, current⟩ ⟨size, prior⟩
  change current.val.length = cursor.val at size
  change DefinitionRows p current cursor.val at prior
  constructor
  · intro result stopped
    simp only [opt.facts.check_loop1.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i outside
      cases Result.ok_injective stopped
      have complete : p.functions.val.length ≤ cursor.val := by simpa using outside
      exact fun i f inside found => prior i f (by omega) found
  · rintro ⟨next, extended⟩ advanced
    simp only [opt.facts.check_loop1.body] at advanced
    split at advanced
    · obtain ⟨defs, checked, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, pushed, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      have count := add1_ok _ _ moved
      have contents := push_ok _ _ _ pushed
      refine ⟨by simp [contents, size, count], fun i f earlier found => ?_⟩
      change i.val < next.val at earlier
      by_cases here : i = cursor
      · subst i
        unfold opt.facts.check_defs at checked
        obtain ⟨_, read, computed⟩ := (bind_eq_ok _ _ _).mp checked
        obtain ⟨inside, actual⟩ := vidx_ok _ _ _ read
        rw [List.getElem?_eq_getElem inside, ← actual] at found
        cases Option.some.inj found
        refine ⟨defs, ?_, computed⟩
        rw [contents, ← size, List.getElem?_append_right (Nat.le_refl _)]
        simp
      · have different : i.val ≠ cursor.val := fun equal => here (UScalar.eq_of_val_eq equal)
        have earlier : i.val < cursor.val := by omega
        obtain ⟨defs, stored, exactDef⟩ := prior i f earlier found
        exact ⟨defs, by rwa [contents, List.getElem?_append_left (by omega)], exactDef⟩
    · cases Result.ok_injective advanced

/-- A run of the actual checker, including initialization, worklist exhaustion
and final cleanup. The live bitmap in `exhausted` is the one the checker used. -/
def CheckerRun (p : ssa.SsaProgram) (w : Slice witness.FuncFactsWitness)
    (exhausted : opt.facts.CheckRun) (facts : opt.facts.Facts) : Prop :=
  let nf := p.functions.len
  ∃ calls info installed defs analyzed started cleaned,
    opt.facts.check_loop0 p.atom_table p.functions p.exports p.literals p.on_load p.records nf
      (alloc.vec.Vec.with_capacity _ nf) 0#usize = ok calls ∧
    opt.facts.CallInfo.new p calls = ok info ∧
    opt.facts.check_install_with p w info = ok installed ∧
    opt.facts.check_loop1 p.atom_table p.functions p.exports p.literals p.on_load p.records nf 0#usize
      (alloc.vec.Vec.with_capacity _ nf) = ok defs ∧
    opt.facts.check_loop2 p.atom_table p.functions p.exports p.literals p.on_load p.records nf
      0#usize installed defs = ok analyzed ∧
    opt.facts.CheckRun.new p analyzed defs info = ok started ∧
    opt.facts.CheckRun.finish_loop0 started p true = ok exhausted ∧
    opt.facts.CheckRun.finish_loop1 exhausted p 0#usize = ok cleaned ∧
    cleaned.facts = facts

/-- The actual global worklist finishes with current block and call argument
checks for every live function. The returned table preserves every claim
whose definition is executable and keeps the return and executor tables. -/
theorem before_cleanup {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness} {facts : opt.facts.Facts}
    (fits : p.functions.val.length ≤ UScalar.max .U32) (ran : opt.facts.check p w = ok facts) :
    ∃ final : opt.facts.CheckRun,
      CheckerRun p w final facts ∧
      (∀ id : U32, bmem final.live id.val = true → Checked p final.defs_all final.facts id) ∧
      DefinitionRows p final.defs_all p.functions.val.length ∧
      FactDefaults.DefaultValues final.facts ∧ FactExecRows.ExecutableRows p final.defs_all final.facts ∧
      facts.accepted = final.facts.accepted ∧ facts.exec = final.facts.exec ∧ facts.rets = final.facts.rets ∧
      WeakenedValues final.facts facts ∧
      ∀ (fi v : Nat) defs, final.defs_all.val[fi]? = some defs →
        ExecutableDefinition final.facts fi defs.deref v →
        valueClaim facts.vals fi v = valueClaim final.facts.vals fi v := by
  simp only [opt.facts.check] at ran
  obtain ⟨_, calls, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, info, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, installed, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨defs, definitions, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨initialFacts, analyzed, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨start, initialized, ran⟩ := (bind_eq_ok _ _ _).mp ran
  simp only [opt.facts.CheckRun.finish] at ran
  obtain ⟨final, drained, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, cleaned, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases Result.ok_injective ran
  obtain ⟨startInfo, startDefs, startMarks, initial⟩ := FactRun.initial_fresh fits initialized
  have covers : FactRun.Covers p start.info :=
    startInfo.symm ▸ FactRun.rows_cover fits (FactCallGraph.check_calls_exact calls) info
  have initializedFacts : start.facts = initialFacts := FactRun.initial_facts initialized
  have property : FactDefaults.DefaultValues start.facts ∧ FactExecRows.ExecutableRows p defs start.facts :=
    initializedFacts.symm ▸ FactExecRows.analyze_rows (FactDefaults.installed_defaults installed) analyzed
  obtain ⟨_, sameDefs, ⟨defaultValues, executableRows⟩, checked⟩ :=
    FactRun.drain_fresh FactExecRows.downgrade_preserves property covers
      (FactCheckMarks.certificates covers) startMarks initial drained
  obtain ⟨accepted, exec, rets⟩ := finish_cleanup_claims cleaned
  have finalDefs := sameDefs.trans startDefs
  refine ⟨final, ?_, checked, finalDefs.symm ▸ check_defs_rows definitions, defaultValues,
    finalDefs.symm ▸ executableRows, accepted, exec, rets, finish_values_weaken cleaned,
    fun _ _ _ row executable => finish_preserves_executable_value cleaned row executable⟩
  exact ⟨_, _, _, _, initialFacts, start, _, calls, info, installed, definitions, analyzed, initialized,
    drained, cleaned, rfl⟩

end BeamcProofs.Opt.Extracted.FactSoundness
