import BeamcProofs.Opt.Extracted.LocalFixpointMeet

namespace BeamcProofs.Opt.Extracted.LocalFixpoint

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)

private theorem instruction_facts {lits facts f modAtom funAtom arity conv params returns blocks types
    candidate known counts exec thresholds scratch defs uses changed row start result}
    (run : opt.fold.local_fixpoint_loop1_loop0_loop0_loop0 lits facts f modAtom funAtom arity conv
      params returns blocks types candidate known counts exec thresholds scratch defs uses changed row start =
        ok result) : result.1 = facts := by
  unfold opt.fold.local_fixpoint_loop1_loop0_loop0_loop0 at run
  refine loop_partial _ (fun _ => True) (fun result => result.1 = facts) ?_ _ trivial _ run
  rintro ⟨cv, known, counts, exec, out, ds, us, changed, i⟩ _
  constructor
  · intro result stop
    simp only [opt.fold.local_fixpoint_loop1_loop0_loop0_loop0.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop; rfl
  · intros; trivial

private theorem block_facts {lits facts f modAtom funAtom arity conv params returns blocks types graph defs
    candidate known counts exec thresholds scratch ds uses changed start result}
    (run : opt.fold.local_fixpoint_loop1_loop0_loop0 lits facts f modAtom funAtom arity conv params
      returns blocks types graph defs candidate known counts exec thresholds scratch ds uses changed start =
        ok result) : result.1 = facts := by
  unfold opt.fold.local_fixpoint_loop1_loop0_loop0 at run
  refine loop_partial _ (fun state => state.1 = facts) (fun result => result.1 = facts) ?_ _ rfl _ run
  rintro ⟨current, cv, known, counts, exec, scratch, ds, uses, changed, r⟩ h
  change current = facts at h
  subst current
  constructor
  · intro result stop
    simp only [opt.fold.local_fixpoint_loop1_loop0_loop0.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop; rfl
  · rintro ⟨current, cv', known', counts', exec', out', ds', us', changed', r'⟩ step
    simp only [opt.fold.local_fixpoint_loop1_loop0_loop0.body, lift, bind_ok] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨found, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases found with
      | false =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step; rfl
      | true =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨f', _, _, _, _, _, _, _, _, _⟩, analyzed, step⟩ := (bind_eq_ok _ _ _).mp step
        have same := instruction_facts analyzed
        obtain ⟨⟨term, condition⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases condition with
        | false =>
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          exact same
        | true =>
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨_, _, _, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          exact same
    · cases Result.ok_injective step

private theorem iterate_facts {lits facts f modAtom funAtom arity conv params returns blocks types nb graph defs
    candidate known counts exec thresholds scratch ds uses changed start result}
    (run : opt.fold.local_fixpoint_loop1_loop0 lits facts f modAtom funAtom arity conv params returns
      blocks types nb graph defs candidate known counts exec thresholds scratch ds uses changed start =
        ok result) : result.1 = facts := by
  unfold opt.fold.local_fixpoint_loop1_loop0 at run
  refine loop_partial _ (fun state => state.1 = facts) (fun result => result.1 = facts) ?_ _ rfl _ run
  rintro ⟨current, g, cv, known, counts, exec, out, ds, us, changed, iter⟩ h
  change current = facts at h
  subst current
  constructor
  · intro result stop
    simp only [opt.fold.local_fixpoint_loop1_loop0.body] at stop
    cases changed with
    | false => cases Result.ok_injective stop; rfl
    | true =>
      obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      split at stop
      · simp [bind_eq_ok] at stop
      · cases Result.ok_injective stop; rfl
  · rintro ⟨next, g', cv', known', counts', exec', out', ds', us', changed', iter'⟩ step
    simp only [opt.fold.local_fixpoint_loop1_loop0.body] at step
    cases changed with
    | false => cases Result.ok_injective step
    | true =>
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨f', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, scanned, step⟩ :=
          (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        exact block_facts scanned
      · cases Result.ok_injective step

/-- The solver's repair rounds never mutate the input fact table. The
only production writes to it occur after the inductiveness check. -/
theorem solver_facts {lits facts f modAtom funAtom arity conv params returns blocks types nb graph defs
    candidate known counts exec thresholds scratch ds uses round outer result}
    (run : opt.fold.local_fixpoint_loop1 lits facts f modAtom funAtom arity conv params returns blocks
      types nb graph defs candidate known counts exec thresholds scratch ds uses round outer = ok result) :
    result.1 = facts := by
  unfold opt.fold.local_fixpoint_loop1 at run
  refine loop_partial _ (fun state => state.1 = facts) (fun result => result.1 = facts) ?_ _ rfl _ run
  rintro ⟨current, g, cv, known, counts, exec, out, ds, us, round, outer⟩ h
  change current = facts at h
  subst current
  constructor
  · intro result stop
    simp only [opt.fold.local_fixpoint_loop1.body] at stop
    cases outer with
    | true => simp [bind_eq_ok] at stop
    | false => cases Result.ok_injective stop; rfl
  · rintro ⟨next, g', cv', known', counts', exec', out', ds', us', round', outer'⟩ step
    simp only [opt.fold.local_fixpoint_loop1.body] at step
    cases outer with
    | false => cases Result.ok_injective step
    | true =>
      obtain ⟨⟨f', _, _, _, _, _, _, _, _⟩, scanned, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _, _, fixed⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases fixed <;> cases Result.ok_injective step <;> exact iterate_facts scanned

end BeamcProofs.Opt.Extracted.LocalFixpoint
