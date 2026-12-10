import BeamcProofs.Ssa.VerifyCommon
import BeamcCore.Opt.Funs
import BeamcProofs.Opt.Extracted.MergeBlocks

/-!
# Route B validated steps (M1b): what an extracted wrapper run produced

`opt.rewrite.schedule_validated` / `remat_validated` (Rust `opt/rewrite.rs`) either ran the
pass unvalidated (`OptStats.opt_verify_on = false`, the default build), kept their input, or
replaced it by an output that the extracted validator `opt_verify.validate_same_cfg` accepted.
These lemmas read that three-way split off an actual run; the stage proofs take each case from
its own source (the unvalidated pass's premise, identity, the validator theorem).
-/

namespace BeamcProofs.Opt.Extracted.ValidatedSteps

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)

/-- `take_validated f g`: either `g` was taken and the validator accepted it, or `f` was kept. -/
theorem take_validated_cases {f g out : ssa.SsaFunction} {pass : U8} {st st' : opt.OptStats}
    {taken : Bool} (run : opt.rewrite.take_validated f g pass st = ok (taken, out, st')) :
    (out = g ∧ opt_verify.validate_same_cfg f g = ok opt_verify.VALID) ∨ out = f := by
  unfold opt.rewrite.take_validated at run
  obtain ⟨code, checked, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · rename_i valid
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    have same := ok_injective run
    simp only [Prod.mk.injEq] at same
    exact .inl ⟨same.2.1.symm, valid ▸ checked⟩
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    have same := ok_injective run
    simp only [Prod.mk.injEq] at same
    exact .inr same.2.1.symm

/-- The three ways a validated step can end. -/
inductive StepOutcome (pass : ssa.SsaFunction → Result (U32 × ssa.SsaFunction))
    (f g : ssa.SsaFunction) : Prop where
  /-- Validation off: the pass ran as before M1b. -/
  | raw (n : U32) (run : pass f = ok (n, g))
  /-- The input was kept (nothing to do, nothing changed, or a rejection). -/
  | kept (same : g = f)
  /-- The pass ran on (a clone of) the input and the validator accepted its output. -/
  | validated (n : U32) (run : pass f = ok (n, g))
      (valid : opt_verify.validate_same_cfg f g = ok opt_verify.VALID)

/-- Every outcome is a run of the pass or the identity (the validated case carries its run). -/
theorem StepOutcome.run_or_same {pass : ssa.SsaFunction → Result (U32 × ssa.SsaFunction)}
    {f g : ssa.SsaFunction} (outcome : StepOutcome pass f g) :
    ∃ n, pass f = ok (n, g) ∨ (n = 0#u32 ∧ g = f) := by
  rcases outcome with ⟨n, run⟩ | same | ⟨n, run, _⟩
  · exact ⟨n, .inl run⟩
  · exact ⟨0#u32, .inr ⟨rfl, same⟩⟩
  · exact ⟨n, .inl run⟩

theorem schedule_validated_outcome {f g : ssa.SsaFunction} {st st' : opt.OptStats} {n : U32}
    (run : opt.rewrite.schedule_validated f st = ok (n, g, st')) :
    StepOutcome opt.rewrite.schedule_coalesce_adjacent_arith f g := by
  unfold opt.rewrite.schedule_validated at run
  split at run
  · obtain ⟨b, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · obtain ⟨copy, cloned, run⟩ := (bind_eq_ok _ _ _).mp run
      have copySame : copy = f :=
        Result.ok_injective (cloned.symm.trans (MergeBlocks.clone_function f))
      subst copySame
      obtain ⟨⟨m, g1⟩, scheduled, run⟩ := (bind_eq_ok _ _ _).mp run
      change (if m = 0#u32 then _ else _) = _ at run
      split at run
      · have same := ok_injective run
        simp only [Prod.mk.injEq] at same
        exact .kept same.2.1.symm
      · obtain ⟨⟨taken, out, st1⟩, took, run⟩ := (bind_eq_ok _ _ _).mp run
        change (if taken = true then _ else _) = _ at run
        have result : out = g := by
          split at run <;> (have same := ok_injective run; simp only [Prod.mk.injEq] at same; exact same.2.1)
        subst result
        rcases take_validated_cases took with ⟨taken, valid⟩ | kept
        · subst taken; exact .validated _ scheduled valid
        · exact .kept kept
    · have same := ok_injective run
      simp only [Prod.mk.injEq] at same
      exact .kept same.2.1.symm
  · obtain ⟨⟨m, g1⟩, scheduled, run⟩ := (bind_eq_ok _ _ _).mp run
    change ok _ = _ at run
    have same := ok_injective run
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl, _⟩ := same
    exact .raw _ scheduled

theorem remat_validated_outcome {f g : ssa.SsaFunction} {st st' : opt.OptStats} {n : U32}
    (run : opt.rewrite.remat_validated f st = ok (n, g, st')) :
    StepOutcome opt.rewrite.remat_consts f g := by
  unfold opt.rewrite.remat_validated at run
  split at run
  · obtain ⟨b, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · obtain ⟨copy, cloned, run⟩ := (bind_eq_ok _ _ _).mp run
      have copySame : copy = f :=
        Result.ok_injective (cloned.symm.trans (MergeBlocks.clone_function f))
      subst copySame
      obtain ⟨⟨m, g1⟩, rematerialized, run⟩ := (bind_eq_ok _ _ _).mp run
      change (if m = 0#u32 then _ else _) = _ at run
      split at run
      · have same := ok_injective run
        simp only [Prod.mk.injEq] at same
        exact .kept same.2.1.symm
      · obtain ⟨⟨taken, out, st1⟩, took, run⟩ := (bind_eq_ok _ _ _).mp run
        change (if taken = true then _ else _) = _ at run
        have result : out = g := by
          split at run <;> (have same := ok_injective run; simp only [Prod.mk.injEq] at same; exact same.2.1)
        subst result
        rcases take_validated_cases took with ⟨taken, valid⟩ | kept
        · subst taken; exact .validated _ rematerialized valid
        · exact .kept kept
    · have same := ok_injective run
      simp only [Prod.mk.injEq] at same
      exact .kept same.2.1.symm
  · obtain ⟨⟨m, g1⟩, rematerialized, run⟩ := (bind_eq_ok _ _ _).mp run
    change ok _ = _ at run
    have same := ok_injective run
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl, _⟩ := same
    exact .raw _ rematerialized

/-- A `cleanup_then_schedule` run from some statistics: the statistics are reporting only, so
the stage proofs quantify them away. -/
def CleansTo (f g : ssa.SsaFunction) : Prop :=
  ∃ st st', opt.rewrite.cleanup_then_schedule f st = ok (g, st')

/-- A `forward_single_pred_params` run from some statistics. -/
def ForwardsTo (f : ssa.SsaFunction) (n : U32) (g : ssa.SsaFunction) : Prop :=
  ∃ st st', opt.rewrite.forward_single_pred_params f st = ok (n, g, st')

/-- Statistics of a default (unvalidated) build: every counter zero, `opt_verify_on = false`.
Concrete fixtures run the optimizer with it, so the wrappers take their pre-M1b path. -/
def offStats : opt.OptStats :=
  { facts_accepted := 0#u32, facts_rejected := 0#u32, inlined := 0#u32, tco_loops := 0#u32
    sroa_sites := 0#u32, dual_abi := 0#u32, gvn_removed := 0#u32, licm_hoisted := 0#u32
    unboxed := 0#u32, sroa_phis := 0#u32, spec_loops := 0#u32
    escape := { stack_alloc := 0#u32, move_on_send := 0#u32, inplace_reuse_verified := 0#u32
                rejected := 0#u32 }
    flags_cleared := 0#u32, bs_starts_hoisted := 0#u32, spec_returns := 0#u32
    boxes_sunk := 0#u32, fell_back := false, opt_verify_on := false
    opt_verify_validated := 0#u32, opt_verify_rejected := 0#u32, opt_verify_reject_fn := 0#u32
    opt_verify_reject_pass := 0#u8, opt_verify_reject_code := 0#u8 }

/-! ## The default build: validation off

With `opt_verify_on = false` the wrappers are the raw passes and leave the statistics alone, so a
run from one such statistics transfers to any other (the concrete fixtures evaluate with
`offStats` and the pipeline proofs read the stats of the run they are in). -/

theorem schedule_validated_off_inv {f g : ssa.SsaFunction} {st st' : opt.OptStats} {n : U32}
    (off : st.opt_verify_on = false) (run : opt.rewrite.schedule_validated f st = ok (n, g, st')) :
    opt.rewrite.schedule_coalesce_adjacent_arith f = ok (n, g) ∧ st' = st := by
  unfold opt.rewrite.schedule_validated at run
  rw [off] at run
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨⟨m, g1⟩, scheduled, run⟩ := (bind_eq_ok _ _ _).mp run
  change ok _ = _ at run
  simp only [Result.ok.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl, rfl⟩ := run
  exact ⟨scheduled, rfl⟩

theorem schedule_validated_off_run {f g : ssa.SsaFunction} {st : opt.OptStats} {n : U32}
    (off : st.opt_verify_on = false)
    (run : opt.rewrite.schedule_coalesce_adjacent_arith f = ok (n, g)) :
    opt.rewrite.schedule_validated f st = ok (n, g, st) := by
  unfold opt.rewrite.schedule_validated
  rw [off]
  simp only [Bool.false_eq_true, ↓reduceIte, run, bind_ok]
  rfl

theorem remat_validated_off_inv {f g : ssa.SsaFunction} {st st' : opt.OptStats} {n : U32}
    (off : st.opt_verify_on = false) (run : opt.rewrite.remat_validated f st = ok (n, g, st')) :
    opt.rewrite.remat_consts f = ok (n, g) ∧ st' = st := by
  unfold opt.rewrite.remat_validated at run
  rw [off] at run
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨⟨m, g1⟩, rematerialized, run⟩ := (bind_eq_ok _ _ _).mp run
  change ok _ = _ at run
  simp only [Result.ok.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl, rfl⟩ := run
  exact ⟨rematerialized, rfl⟩

theorem remat_validated_off_run {f g : ssa.SsaFunction} {st : opt.OptStats} {n : U32}
    (off : st.opt_verify_on = false) (run : opt.rewrite.remat_consts f = ok (n, g)) :
    opt.rewrite.remat_validated f st = ok (n, g, st) := by
  unfold opt.rewrite.remat_validated
  rw [off]
  simp only [Bool.false_eq_true, ↓reduceIte, run, bind_ok]
  rfl

/-- A `cleanup_then_schedule` run with validation off transfers to any statistics with validation
off, which it returns unchanged. -/
theorem cleanup_then_schedule_transfer {f g : ssa.SsaFunction} {st₀ st₀' st : opt.OptStats}
    (off₀ : st₀.opt_verify_on = false) (off : st.opt_verify_on = false)
    (run : opt.rewrite.cleanup_then_schedule f st₀ = ok (g, st₀')) :
    opt.rewrite.cleanup_then_schedule f st = ok (g, st) := by
  unfold opt.rewrite.cleanup_then_schedule at run ⊢
  obtain ⟨f1, cleaned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨k, f2, st1⟩, scheduled, run⟩ := (bind_eq_ok _ _ _).mp run
  change ok _ = _ at run
  simp only [Result.ok.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, -⟩ := run
  simp only [cleaned, bind_ok,
    schedule_validated_off_run off (schedule_validated_off_inv off₀ scheduled).1]
  rfl

/-- A `forward_single_pred_params` run with validation off transfers likewise. -/
theorem forward_transfer {f g : ssa.SsaFunction} {n : U32} {st₀ st₀' st : opt.OptStats}
    (off₀ : st₀.opt_verify_on = false) (off : st.opt_verify_on = false)
    (run : opt.rewrite.forward_single_pred_params f st₀ = ok (n, g, st₀')) :
    opt.rewrite.forward_single_pred_params f st = ok (n, g, st) := by
  simp only [opt.rewrite.forward_single_pred_params] at run ⊢
  obtain ⟨edges, incoming, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨preds, counted, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨initial, identity, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨rows, table, k⟩, scan, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨forwarded, forward, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨u, unrolled⟩, unroll, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨intermediate, added, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r, rematerialized, st1⟩, remat, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨count, sum, run⟩ := (bind_eq_ok _ _ _).mp run
  have rematRaw := (remat_validated_off_inv off₀ remat).1
  change ok _ = _ at run
  simp only [Result.ok.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl, -⟩ := run
  refine (bind_eq_ok _ _ _).mpr ⟨_, incoming, ?_⟩
  refine (bind_eq_ok _ _ _).mpr ⟨_, counted, ?_⟩
  refine (bind_eq_ok _ _ _).mpr ⟨_, identity, ?_⟩
  refine (bind_eq_ok _ _ _).mpr ⟨_, scan, ?_⟩
  refine (bind_eq_ok _ _ _).mpr ⟨_, forward, ?_⟩
  refine (bind_eq_ok _ _ _).mpr ⟨_, unroll, ?_⟩
  refine (bind_eq_ok _ _ _).mpr ⟨_, added, ?_⟩
  refine (bind_eq_ok _ _ _).mpr ⟨_, remat_validated_off_run off rematRaw, ?_⟩
  refine (bind_eq_ok _ _ _).mpr ⟨_, sum, ?_⟩
  rfl

theorem offStats_off : offStats.opt_verify_on = false := rfl

/-! ## Inputs the passes leave unchanged

For an input on which the raw pass is a no-op, the wrapper returns the input in either mode
(the concrete fixtures run on such inputs). -/

theorem schedule_validated_fixed {f g : ssa.SsaFunction} {st st' : opt.OptStats} {n k : U32}
    (fixed : opt.rewrite.schedule_coalesce_adjacent_arith f = ok (k, f))
    (run : opt.rewrite.schedule_validated f st = ok (n, g, st')) : g = f := by
  rcases schedule_validated_outcome run with ⟨_, raw⟩ | same | ⟨_, raw, _⟩
  · exact congrArg Prod.snd (ok_injective (raw.symm.trans fixed))
  · exact same
  · exact congrArg Prod.snd (ok_injective (raw.symm.trans fixed))

theorem CleansTo.fixed {f f1 g : ssa.SsaFunction} {k : U32}
    (cleaned : opt.rewrite.cleanup f = ok f1)
    (fixed : opt.rewrite.schedule_coalesce_adjacent_arith f1 = ok (k, f1))
    (run : CleansTo f g) : g = f1 := by
  obtain ⟨_, _, run⟩ := run
  unfold opt.rewrite.cleanup_then_schedule at run
  obtain ⟨f1', cleaned', run⟩ := (bind_eq_ok _ _ _).mp run
  cases ok_injective (cleaned'.symm.trans cleaned)
  obtain ⟨⟨_, g', _⟩, scheduled, run⟩ := (bind_eq_ok _ _ _).mp run
  change ok _ = _ at run
  simp only [Result.ok.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, -⟩ := run
  exact schedule_validated_fixed fixed scheduled

theorem remat_validated_fixed {f g : ssa.SsaFunction} {st st' : opt.OptStats} {n : U32}
    (fixed : opt.rewrite.remat_consts f = ok (0#u32, f))
    (run : opt.rewrite.remat_validated f st = ok (n, g, st')) : n = 0#u32 ∧ g = f := by
  unfold opt.rewrite.remat_validated at run
  split at run
  · obtain ⟨b, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · obtain ⟨copy, cloned, run⟩ := (bind_eq_ok _ _ _).mp run
      have copySame : copy = f :=
        Result.ok_injective (cloned.symm.trans (MergeBlocks.clone_function f))
      subst copySame
      obtain ⟨⟨m, g1⟩, rematerialized, rest⟩ := (bind_eq_ok _ _ _).mp run
      have same := ok_injective (rematerialized.symm.trans fixed)
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      change (if (0#u32 : U32) = 0#u32 then _ else _) = _ at rest
      rw [if_pos rfl] at rest
      simp only [Result.ok.injEq, Prod.mk.injEq] at rest
      exact ⟨rest.1.symm, rest.2.1.symm⟩
    · simp only [Result.ok.injEq, Prod.mk.injEq] at run
      exact ⟨run.1.symm, run.2.1.symm⟩
  · obtain ⟨⟨m, g1⟩, rematerialized, rest⟩ := (bind_eq_ok _ _ _).mp run
    have same := ok_injective (rematerialized.symm.trans fixed)
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    change ok _ = _ at rest
    simp only [Result.ok.injEq, Prod.mk.injEq] at rest
    exact ⟨rest.1.symm, rest.2.1.symm⟩

/-- A `cleanup_then_schedule` run with validation off, from the two raw phases. -/
theorem cleanup_then_schedule_off {f f1 g : ssa.SsaFunction} {st : opt.OptStats} {k : U32}
    (off : st.opt_verify_on = false) (cleaned : opt.rewrite.cleanup f = ok f1)
    (scheduled : opt.rewrite.schedule_coalesce_adjacent_arith f1 = ok (k, g)) :
    opt.rewrite.cleanup_then_schedule f st = ok (g, st) := by
  unfold opt.rewrite.cleanup_then_schedule
  simp only [cleaned, bind_ok, schedule_validated_off_run off scheduled]
  rfl

end BeamcProofs.Opt.Extracted.ValidatedSteps
