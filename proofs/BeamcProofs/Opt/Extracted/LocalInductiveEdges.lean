import BeamcProofs.Opt.Extracted.LocalInductiveChecks

namespace BeamcProofs.Opt.Extracted.LocalInductive

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok add1_ok cast_usize)
open Specret (read_row)

def ArgumentChecks (cv : Slice Fact) (refinement : opt.facts.EdgeRefine) (params args : Values) : Prop :=
  ∀ (q : Nat) (arg param : ssa.ValId), args.val[q]? = some arg → params.val[q]? = some param →
    ∃ passed claim, opt.facts.edge_arg_fact refinement cv arg = ok passed ∧
      cv.val[param.val]? = some claim ∧ opt.facts.leq passed claim = ok true

theorem arguments {cv : Slice Fact} {refinement : opt.facts.EdgeRefine} {params args : Values} {valid : Bool}
    (run : opt.fold.local_inductive_loop1_loop1_loop0 cv valid refinement.feasible refinement.n
      refinement.vals refinement.facts params args 0#usize = ok true) :
    valid = true ∧ ArgumentChecks cv refinement params args := by
  cases refinement with
  | mk feasible n vals facts =>
    unfold opt.fold.local_inductive_loop1_loop1_loop0 at run
    let check (q : Nat) : Prop := ∀ arg param, args.val[q]? = some arg → params.val[q]? = some param →
      ∃ passed claim, opt.facts.edge_arg_fact ⟨feasible, n, vals, facts⟩ cv arg = ok passed ∧
        cv.val[param.val]? = some claim ∧ opt.facts.leq passed claim = ok true
    have covered := accepted_scan _ (fun (s : Bool × Usize) => s.2.val) Prod.fst id
      (min args.val.length params.val.length) check ?_ ?_ run rfl
    · refine ⟨covered.1, fun q arg param atArg atParam => covered.2 q (Nat.zero_le _) ?_ arg param atArg atParam⟩
      exact Nat.lt_min.mpr ⟨(List.getElem?_eq_some_iff.mp atArg).1, (List.getElem?_eq_some_iff.mp atParam).1⟩
    · rintro ⟨good, q⟩ result stop
      simp only [opt.fold.local_inductive_loop1_loop1_loop0.body] at stop
      split at stop
      · split at stop
        · simp [bind_eq_ok, lift] at stop
        · rename_i finished
          cases Result.ok_injective stop
          exact ⟨rfl, le_trans (Nat.min_le_right _ _) (by simpa using finished)⟩
      · rename_i finished
        cases Result.ok_injective stop
        exact ⟨rfl, le_trans (Nat.min_le_left _ _) (by simpa using finished)⟩
    · rintro ⟨good, q⟩ ⟨next, q'⟩ step
      simp only [opt.fold.local_inductive_loop1_loop1_loop0.body] at step
      split at step
      · rename_i inArgs
        split at step
        · rename_i inParams
          obtain ⟨arg, aRead, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨passed, refined, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨param, pRead, step⟩ := (bind_eq_ok _ _ _).mp step
          simp only [lift, bind_ok] at step
          obtain ⟨claim, declared, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨leq, ordered, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨flag, flagEq, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          refine ⟨add1_ok _ _ advance, Nat.lt_min.mpr ⟨inArgs, inParams⟩, ?_⟩
          intro accepted
          have compared : leq = true := by
            cases leq with
            | true => rfl
            | false => cases (Result.ok_injective flagEq).trans accepted
          subst leq
          refine ⟨(Result.ok_injective flagEq).trans accepted, ?_⟩
          intro left right atLeft atRight
          have leftEq := Option.some.inj ((read_row aRead).symm.trans atLeft)
          have rightEq := Option.some.inj ((read_row pRead).symm.trans atRight)
          subst left right
          exact ⟨passed, claim, refined, by simpa only [cast_usize] using slice_read declared, ordered⟩
        · cases Result.ok_injective step
      · cases Result.ok_injective step

abbrev Arms := alloc.vec.Vec (U32 × ssa.BlockId)

/-- The checker visits every enumerated arm. A feasible arm has an
in-range target. When arguments are present, it checks every paired slot.
Complete binding also requires the ordinary CFG arity invariant. -/
def ArmCheck (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite) (cv : Slice Fact)
    (term : ssa.SsaTerm) (entry : U32 × ssa.BlockId) : Prop :=
  ∃ refinement, opt.facts.refine_arm f defs cv term entry.1 = ok refinement ∧
    (refinement.feasible = true → ∃ target args,
      f.blocks.val[entry.2.val]? = some target ∧ opt.ir.arm_args term entry.1 = ok args ∧
        ∀ actual, args = some actual → ArgumentChecks cv refinement target.params actual)

theorem arms_checked {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite} {cv : Slice Fact}
    {term : ssa.SsaTerm} {arms : Arms} {valid : Bool}
    (run : opt.fold.local_inductive_loop1_loop1 f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types defs cv valid term arms 0#usize = ok true) :
    valid = true ∧ ∀ (q : Nat) entry, arms.val[q]? = some entry → ArmCheck f defs cv term entry := by
  unfold opt.fold.local_inductive_loop1_loop1 at run
  have covered := accepted_scan _ (fun (s : Bool × Usize) => s.2.val) Prod.fst id arms.val.length
    (fun q => ∀ entry, arms.val[q]? = some entry → ArmCheck f defs cv term entry) ?_ ?_ run rfl
  · exact ⟨covered.1, fun q entry atEntry =>
      covered.2 q (Nat.zero_le _) (List.getElem?_eq_some_iff.mp atEntry).1 entry atEntry⟩
  · rintro ⟨good, q⟩ result stop
    simp only [opt.fold.local_inductive_loop1_loop1.body] at stop
    split at stop
    · obtain ⟨⟨_, _⟩, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      split at stop
      · simp only [lift, bind_ok] at stop
        obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        obtain ⟨args, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
        cases args <;> simp [bind_eq_ok] at stop
      · simp [bind_eq_ok] at stop
    · rename_i complete
      cases Result.ok_injective stop
      exact ⟨rfl, by simpa using complete⟩
  · rintro ⟨good, q⟩ ⟨next, q'⟩ step
    simp only [opt.fold.local_inductive_loop1_loop1.body] at step
    split at step
    · rename_i inside
      obtain ⟨⟨arm, block⟩, atArm, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨refinement, refined, step⟩ := (bind_eq_ok _ _ _).mp step
      have checkArm (entry : U32 × ssa.BlockId) (read : arms.val[q.val]? = some entry) : entry = (arm, block) :=
        Option.some.inj (read.symm.trans (read_row atArm))
      split at step
      · simp only [lift, bind_ok] at step
        obtain ⟨target, atTarget, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨args, readArgs, step⟩ := (bind_eq_ok _ _ _).mp step
        have located : f.blocks.val[block.val]? = some target := by simpa only [cast_usize] using read_row atTarget
        cases args with
        | none =>
          obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          refine ⟨add1_ok _ _ advance, inside, fun accepted => ⟨accepted, ?_⟩⟩
          intro entry read
          rw [checkArm entry read]
          exact ⟨refinement, refined, fun _ => ⟨target, none, located, readArgs, by simp⟩⟩
        | some actual =>
          obtain ⟨_, checked, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          refine ⟨add1_ok _ _ advance, inside, ?_⟩
          intro accepted
          change next = true at accepted
          rw [accepted] at checked
          obtain ⟨prior, check⟩ := arguments checked
          refine ⟨prior, fun entry read => ?_⟩
          rw [checkArm entry read]
          exact ⟨refinement, refined, fun _ => ⟨target, some actual, located, readArgs,
            fun _ eq => (Option.some.inj eq) ▸ check⟩⟩
      · rename_i infeasible
        obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        refine ⟨add1_ok _ _ advance, inside, fun accepted => ⟨accepted, ?_⟩⟩
        intro entry read
        rw [checkArm entry read]
        exact ⟨refinement, refined, fun truth => False.elim (infeasible truth)⟩
    · cases Result.ok_injective step

end BeamcProofs.Opt.Extracted.LocalInductive
