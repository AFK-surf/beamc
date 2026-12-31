import BeamcProofs.Opt.Extracted.FactLiveSoundness
import BeamcProofs.Opt.FullPassSound.Fold.Cloning

namespace BeamcProofs.Opt.Extracted.FactRootParameters

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcCore.Opt.FactsCheckProofs (getP get_eq valsOf)
open BeamcCore.Opt.InterfProofs (bmem contains_eq)
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize deref_val vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Opt.FullPassSound.Fold (clone_vector)
open FactDowngrade (downgrade_other)

private abbrev Table := alloc.vec.Vec witness.ValFact
private abbrev Bits := opt.util.BitSet

/-- Entry parameters of each root checked by witness installation have
unrestricted facts. A missing value slot has the production default Any. -/
def RootParameters (functions : alloc.vec.Vec ssa.SsaFunction) (roots : Bits)
    (facts : opt.facts.Facts) : Prop :=
  ∀ fi f entry, bmem roots fi = true →
    functions.val[fi]? = some f → f.blocks.val[0]? = some entry →
    ∀ id ∈ entry.params.val, getP (valsOf facts fi) id = .Any

open Classical in
private theorem param_comparison (fact : witness.ValFact) :
    core.cmp.PartialEq.ne.trait_default witness.ValFact.Insts.CoreCmpPartialEqValFact fact .Any =
      ok (decide (fact ≠ .Any)) := by
  cases fact <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    witness.ValFact.Insts.CoreCmpPartialEqValFact.eq, witness.ValFact.read_discriminant]

private theorem check_parameters {table : Table} {params : alloc.vec.Vec ssa.ValId} {start : Bool}
    (ran : opt.facts.install_claim_loop3 table start params 0#usize = ok true) :
    ∀ id ∈ params.val, getP table.val id = .Any := by
  unfold opt.facts.install_claim_loop3 at ran
  refine loop_partial _
    (fun state : Bool × Usize => state.1 = true →
      ∀ i < state.2.val, ∀ id, params.val[i]? = some id → getP table.val id = .Any)
    (fun result => result = true → ∀ id ∈ params.val, getP table.val id = .Any)
    ?_ _ (by intro _ i inside; simp at inside) _ ran rfl
  rintro ⟨flag, cursor⟩ known
  constructor
  · intro result stopped yes id member
    simp only [opt.facts.install_claim_loop3.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i complete
      cases Result.ok_injective stopped
      have limit : params.val.length ≤ cursor.val := by simpa using complete
      obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp member
      exact known yes i ((List.getElem?_eq_some_iff.mp atIndex).1.trans_le limit) id atIndex
  · rintro ⟨nextFlag, nextIndex⟩ advanced yes i earlier id found
    simp only [opt.facts.install_claim_loop3.body] at advanced
    split at advanced
    · obtain ⟨current, indexRead, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      rw [get_eq, bind_ok, param_comparison, bind_ok] at advanced
      obtain ⟨flag', compared, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      change i < nextIndex.val at earlier
      by_cases any : getP table.val current = .Any
      · have flagOk : flag = true := by
          rw [deref_val] at compared
          exact (Result.ok_injective (by simpa [any] using compared)).trans yes
        have progress := add1_ok _ _ moved
        by_cases here : i = cursor.val
        · subst i
          obtain ⟨inside, inList⟩ := vidx_ok _ _ _ indexRead
          have atIndex : params.val[cursor.val]? = some current :=
            List.getElem?_eq_some_iff.mpr ⟨inside, inList.symm⟩
          exact (Option.some.inj (atIndex.symm.trans found)) ▸ any
        · exact known flagOk i (show i < cursor.val by omega) id found
      · rw [deref_val] at compared
        have impossible : false = true :=
          (Result.ok_injective (by simpa [any] using compared)).trans yes
        cases impossible
    · cases Result.ok_injective advanced

private theorem installed_row {before after : opt.facts.Facts} {fi : Usize}
    {claim : witness.FuncFactsWitness}
    (ran : (do
      let vals ← alloc.vec.CloneVec.clone witness.ValFact.Insts.CoreCloneClone claim.vals
      let (_, putVals) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Table) before.vals fi
      let rets ← alloc.vec.CloneVec.clone witness.ValFact.Insts.CoreCloneClone claim.rets
      let (_, putRets) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Table) before.rets fi
      let (_, accepted) ← before.accepted.insert fi
      ok { before with vals := putVals vals, rets := putRets rets, accepted }) = ok after) :
    valsOf after fi.val = claim.vals.val ∧
      ∀ j, fi.val ≠ j → valsOf after j = valsOf before j := by
  have copy := clone_vector witness.ValFact.Insts.CoreCloneClone (fun _ => rfl)
  simp only [copy, bind_ok] at ran
  obtain ⟨⟨_, _⟩, putVals, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases Result.ok_injective ran
  obtain ⟨inside, _, rfl⟩ := vidx_mut_ok _ _ _ _ putVals
  constructor
  · simp [valsOf, alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside]
  · intro j different
    simp [valsOf, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne different]

set_option maxHeartbeats 800000 in
private theorem installation_other {f : ssa.SsaFunction} {claim : witness.FuncFactsWitness}
    {roots : Bits} {fi : Usize} {before after : opt.facts.Facts}
    (ran : opt.facts.install_claim f claim roots fi before = ok after)
    (j : Nat) (different : fi.val ≠ j) : valsOf after j = valsOf before j := by
  unfold opt.facts.install_claim at ran
  repeat first
    | solve
      | exact (installed_row (claim := claim) (fi := fi) ran).2 j different
      | change ok before = ok after at ran
        cases Result.ok_injective ran
        rfl
    | split at ran
    | obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran

private theorem install_params {f : ssa.SsaFunction} {claim : witness.FuncFactsWitness}
    {roots : Bits} {fi : Usize} {before after : opt.facts.Facts} {entry : ssa.SsaBlock}
    (marked : bmem roots fi.val = true)
    (found : f.blocks.val[0]? = some entry)
    (prior : ∀ id ∈ entry.params.val, getP (valsOf before fi.val) id = .Any)
    (ran : opt.facts.install_claim f claim roots fi before = ok after) :
    ∀ id ∈ entry.params.val, getP (valsOf after fi.val) id = .Any := by
  have nonempty : alloc.vec.Vec.is_empty f.blocks = ok false := by
    have positive := (List.getElem?_eq_some_iff.mp found).1
    simp [alloc.vec.Vec.is_empty, Nat.ne_of_gt positive]
  have computed : ∀ {actual}, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
      f.blocks 0#usize = ok actual → actual = entry := by
    intro actual read
    obtain ⟨inside, loaded⟩ := vidx_ok _ _ _ read
    have selected : f.blocks.val[(0#usize).val]? = some actual :=
      List.getElem?_eq_some_iff.mpr ⟨inside, loaded.symm⟩
    exact Option.some.inj (selected.symm.trans found)
  have keep (unchanged : ok before = ok after) : ∀ id ∈ entry.params.val,
      getP (valsOf after fi.val) id = .Any := by
    cases Result.ok_injective unchanged
    exact prior
  have pass {initial} (scanned : opt.facts.install_claim_loop3 claim.vals initial entry.params 0#usize = ok true) :
      ∀ id ∈ entry.params.val, getP claim.vals.val id = .Any := check_parameters scanned
  unfold opt.facts.install_claim at ran
  simp only [contains_eq, marked, nonempty, bind_ok, ite_true, Bool.false_eq_true, ite_false] at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨shape, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  by_cases valid : shape = true
  · simp only [valid, ite_true] at ran
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    split at ran <;> try
      obtain ⟨status, validated, ran⟩ := (bind_eq_ok _ _ _).mp ran
      guard_hyp validated :~ opt.facts.install_claim_loop2 claim.rets _ 0#usize = ok status
      by_cases sane : status = true <;> simp only [sane] at ran
    all_goals try solve | exact keep ran
    all_goals
      obtain ⟨actual, loaded, ran⟩ := (bind_eq_ok _ _ _).mp ran
      cases computed loaded
      obtain ⟨flag, checked, ran⟩ := (bind_eq_ok _ _ _).mp ran
      change opt.facts.install_claim_loop3 claim.vals _ entry.params 0#usize = ok flag at checked
      by_cases passed : flag = true
      · simp only [passed, ite_true] at ran
        rw [(installed_row (fi := fi) (claim := claim) ran).1]
        exact pass (passed ▸ checked)
      · simp only [passed] at ran
        exact keep ran
  · simp only [valid] at ran
    exact keep ran

private theorem default_value {facts : opt.facts.Facts} (i : Nat) (id : ssa.ValId)
    (unrestricted : ∀ row : Table, facts.vals.val[i]? = some row → ∀ value ∈ row.val, value = .Any) :
    getP (valsOf facts i) id = .Any := by
  unfold valsOf getP
  rw [List.getD_eq_getElem?_getD]
  cases found : facts.vals.val[i]? with
  | none => rfl
  | some row =>
    simp only [Option.map_some, Option.getD_some]
    cases slot : row.val[id.val]? with
    | none => rfl
    | some value =>
      exact unrestricted row found value (List.mem_of_getElem? slot)

private theorem downgrade_params {p : ssa.SsaProgram} {roots : Bits} {target : Usize}
    {before after : opt.facts.Facts}
    (ran : opt.facts.Facts.downgrade before p target = ok after)
    (prior : RootParameters p.functions roots before) : RootParameters p.functions roots after := by
  intro i f entry root atFunction atEntry id member
  by_cases atTarget : i = target.val
  · subst i
    exact default_value _ _ (FactDefaults.downgrade_target_defaults ran).2
  · have same := (downgrade_other ran (Ne.symm atTarget)).1
    unfold valsOf
    rw [← same]
    exact prior i f entry root atFunction atEntry id member

private theorem install_seen {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness}
    {roots seen dup dupNext : Bits} {start out : opt.facts.Facts}
    (prior : RootParameters p.functions roots start)
    (ran : opt.facts.install_loop0 p.functions w roots p.functions.len start seen dup 0#usize =
      ok (out, dupNext)) : RootParameters p.functions roots out := by
  unfold opt.facts.install_loop0 at ran
  refine loop_partial _ (fun s : opt.facts.Facts × Bits × Bits × Usize =>
    RootParameters p.functions roots s.1) (fun result => RootParameters p.functions roots result.1)
    ?_ _ prior _ ran
  rintro ⟨current, seenBits, dupBits, cursor⟩ claims
  constructor
  · intro result stopped
    simp only [opt.facts.install_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok, lift, bind_ok] at stopped
    · cases Result.ok_injective stopped
      exact claims
  · rintro ⟨next, _, _, _⟩ advanced
    simp only [opt.facts.install_loop0.body] at advanced
    split at advanced
    · obtain ⟨claim, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      simp only [lift, bind_ok] at advanced
      obtain ⟨⟨_, _, _⟩, inserted, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      split at inserted
      · obtain ⟨⟨_, _⟩, _, inserted⟩ := (bind_eq_ok _ _ _).mp inserted
        obtain ⟨⟨_, _⟩, result, inserted⟩ := (bind_eq_ok _ _ _).mp inserted
        cases Result.ok_injective inserted
        split at result
        · obtain ⟨actual, read, result⟩ := (bind_eq_ok _ _ _).mp result
          obtain ⟨_, installed, result⟩ := (bind_eq_ok _ _ _).mp result
          cases Result.ok_injective result
          intro i f entry marked found atEntry id stored
          by_cases same : (UScalar.cast .Usize claim.func).val = i
          · subst i
            obtain ⟨inside, loaded⟩ := vidx_ok _ _ _ read
            have atIndex : p.functions.val[(UScalar.cast .Usize claim.func).val]? = some actual :=
              List.getElem?_eq_some_iff.mpr ⟨inside, loaded.symm⟩
            cases Option.some.inj (atIndex.symm.trans found)
            exact install_params marked atEntry (claims _ actual entry marked atIndex atEntry)
              installed id stored
          · rw [installation_other installed i same]
            exact claims i f entry marked found atEntry id stored
        · obtain ⟨⟨_, _⟩, _, result⟩ := (bind_eq_ok _ _ _).mp result
          cases Result.ok_injective result
          exact claims
      · cases Result.ok_injective inserted
        exact claims
    · cases Result.ok_injective advanced

private theorem discard_duplicates {p : ssa.SsaProgram} {dup roots : Bits}
    {start out : opt.facts.Facts} (prior : RootParameters p.functions roots start)
    (ran : opt.facts.install_loop1 p.atom_table p.functions p.exports p.literals p.on_load p.records
      p.functions.len start dup 0#usize = ok out) : RootParameters p.functions roots out := by
  unfold opt.facts.install_loop1 at ran
  refine loop_partial _ (fun s : opt.facts.Facts × Usize => RootParameters p.functions roots s.1)
    (RootParameters p.functions roots) ?_ _ prior _ ran
  rintro ⟨current, cursor⟩ claims
  constructor
  · intro result stopped
    simp only [opt.facts.install_loop1.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact claims
  · rintro ⟨next, _⟩ advanced
    simp only [opt.facts.install_loop1.body] at advanced
    split at advanced
    · obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, installed, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      split at installed
      · exact downgrade_params installed claims
      · cases Result.ok_injective installed
        exact claims
    · cases Result.ok_injective advanced

/-- The real installation, including duplicate rejection, makes the
production roots safe to enter with arbitrary well-formed arguments. -/
theorem installed_params {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness}
    {info : opt.facts.CallInfo} {facts : opt.facts.Facts}
    (ran : opt.facts.check_install_with p w info = ok facts) :
    RootParameters p.functions info.roots facts := by
  simp only [opt.facts.check_install_with, opt.facts.install] at ran
  obtain ⟨_, initial, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _⟩, loaded, ran⟩ := (bind_eq_ok _ _ _).mp ran
  exact discard_duplicates (install_seen
    (fun i _ _ _ _ _ id _ => default_value i id (fun row found =>
      FactDefaults.all_any_values initial row (List.mem_of_getElem? found))) loaded) ran

private theorem analyze_values {p : ssa.SsaProgram}
    {defs : alloc.vec.Vec (alloc.vec.Vec opt.cfg.DefSite)} {before after : opt.facts.Facts}
    (ran : opt.facts.check_loop2 p.atom_table p.functions p.exports p.literals p.on_load p.records
      p.functions.len 0#usize before defs = ok after) : after.vals = before.vals := by
  unfold opt.facts.check_loop2 at ran
  refine loop_partial _ (fun state : Usize × opt.facts.Facts => state.2.vals = before.vals)
    (fun out => out.vals = before.vals) ?_ _ rfl _ ran
  rintro ⟨current, facts⟩ prior
  constructor
  · intro out stopped
    simp only [opt.facts.check_loop2.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact prior
  · rintro ⟨next, changed⟩ advanced
    simp only [opt.facts.check_loop2.body] at advanced
    split at advanced
    · obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨exec, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, written, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      cases exec
      · cases Result.ok_injective written
        exact prior
      · obtain ⟨⟨_, _⟩, _, written⟩ := (bind_eq_ok _ _ _).mp written
        cases Result.ok_injective written
        exact prior
    · cases Result.ok_injective advanced

/-- Both the exhausted checker table and its cleaned output keep every
entry parameter of every declared root unrestricted. -/
theorem checker_root_parameters {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness}
    {run : opt.facts.CheckRun} {facts : opt.facts.Facts}
    (fits : p.functions.val.length ≤ UScalar.max .U32)
    (trace : FactSoundness.CheckerRun p w run facts)
    {fi : Nat} {f : ssa.SsaFunction} {entry : ssa.SsaBlock}
    (root : FullPassSound.Fold.FactRoot p fi)
    (atFunction : p.functions.val[fi]? = some f)
    (atEntry : f.blocks.val[0]? = some entry) :
    ∀ id ∈ entry.params.val,
      getP (valsOf run.facts fi) id = .Any ∧ getP (valsOf facts fi) id = .Any := by
  obtain ⟨calls, info, installed, _, analyzed, start, cleaned, collected, constructed, install, _,
    exec, initialized, drained, cleanup, rfl⟩ := trace
  have scan := FactCallGraph.check_calls_exact collected
  have rows := (FactCallGraph.call_info_rows scan constructed).1
  have cover : FactRun.Covers p info := FactRun.rows_cover fits scan constructed
  obtain ⟨sameInfo, _, marks, queued⟩ := FactRun.initial_fresh fits initialized
  have atStart : RootParameters p.functions info.roots start.facts := by
    simpa only [RootParameters, valsOf, FactRun.initial_facts initialized, analyze_values exec]
      using installed_params install
  obtain ⟨_, _, final, _⟩ := FactRun.drain_fresh
    (invariant := RootParameters p.functions info.roots) downgrade_params atStart
    (sameInfo.symm ▸ cover) (FactCheckMarks.certificates (sameInfo.symm ▸ cover)) marks queued drained
  have marked := FactSoundness.call_info_roots_cover rows constructed
    (List.getElem?_eq_some_iff.mp atFunction).1 root
  intro id member
  have claim := final fi f entry marked atFunction atEntry id member
  refine ⟨claim, ?_⟩
  rcases FactReadScope.weaker_read (FactValidation.finish_values_weaken cleanup) fi id with same | any
  · exact same.trans claim
  · exact any

end BeamcProofs.Opt.Extracted.FactRootParameters
