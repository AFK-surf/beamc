import BeamcProofs.Opt.FullPassSound.Fold.FactRanges

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Spec (fixMin fixMax)

private theorem threshold_below_bounds {threshold best result : I64} {values : Slice I64} {index : Usize} {ceiling : Int}
    (thresholdFits : threshold.val ≤ ceiling) (initial : fixMin ≤ best.val ∧ best.val ≤ ceiling)
    (ran : opt.facts.threshold_below_loop threshold values best index = ok result) :
    fixMin ≤ result.val ∧ result.val ≤ ceiling := by
  unfold opt.facts.threshold_below_loop at ran
  refine Extracted.loop_partial _ (fun state => fixMin ≤ state.1.val ∧ state.1.val ≤ ceiling)
    (fun word => fixMin ≤ word.val ∧ word.val ≤ ceiling) ?_ _ initial _ ran
  rintro ⟨current, position⟩ bounds
  constructor
  · intro word stop
    simp only [opt.facts.threshold_below_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact bounds
  · rintro ⟨word, next⟩ advance
    simp only [opt.facts.threshold_below_loop.body] at advance
    split at advance
    swap
    · cases Result.ok_injective advance
    simp only [bind_eq_ok] at advance
    obtain ⟨candidate, _, chosen, choice, _, _, advance⟩ := advance
    cases Result.ok_injective advance
    split at choice
    · rename_i permitted
      split at choice
      · rename_i greater
        cases Result.ok_injective choice
        exact ⟨le_trans bounds.1 (le_of_lt greater), le_trans permitted thresholdFits⟩
      · cases Result.ok_injective choice
        exact bounds
    · cases Result.ok_injective choice
      exact bounds

private theorem threshold_above_bounds {threshold best result : I64} {values : Slice I64} {index : Usize} {floor : Int}
    (thresholdFits : floor ≤ threshold.val) (initial : floor ≤ best.val ∧ best.val ≤ fixMax)
    (ran : opt.facts.threshold_above_loop threshold values best index = ok result) :
    floor ≤ result.val ∧ result.val ≤ fixMax := by
  unfold opt.facts.threshold_above_loop at ran
  refine Extracted.loop_partial _ (fun state => floor ≤ state.1.val ∧ state.1.val ≤ fixMax)
    (fun word => floor ≤ word.val ∧ word.val ≤ fixMax) ?_ _ initial _ ran
  rintro ⟨current, position⟩ bounds
  constructor
  · intro word stop
    simp only [opt.facts.threshold_above_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact bounds
  · rintro ⟨word, next⟩ advance
    simp only [opt.facts.threshold_above_loop.body] at advance
    split at advance
    swap
    · cases Result.ok_injective advance
    simp only [bind_eq_ok] at advance
    obtain ⟨candidate, _, chosen, choice, _, _, advance⟩ := advance
    cases Result.ok_injective advance
    split at choice
    · rename_i permitted
      split at choice
      · rename_i smaller
        cases Result.ok_injective choice
        exact ⟨le_trans thresholdFits permitted, le_trans (le_of_lt smaller) bounds.2⟩
      · cases Result.ok_injective choice
        exact bounds
    · cases Result.ok_injective choice
      exact bounds

private theorem threshold_below_sound {threshold result : I64} {values : Slice I64}
    {ceiling : Int} (thresholdFits : threshold.val ≤ ceiling) (within : fixMin ≤ ceiling)
    (ran : opt.facts.threshold_below threshold values = ok result) :
    fixMin ≤ result.val ∧ result.val ≤ ceiling := by
  unfold opt.facts.threshold_below at ran
  rw [bind_eq_ok] at ran
  obtain ⟨start, found, loop⟩ := ran
  have initial := (WP.spec_ok start).mp (found ▸ FactsProofs.fix_min_spec)
  exact threshold_below_bounds thresholdFits ⟨ge_of_eq initial, initial ▸ within⟩ loop

private theorem threshold_above_sound {threshold result : I64} {values : Slice I64}
    {floor : Int} (thresholdFits : floor ≤ threshold.val) (within : floor ≤ fixMax)
    (ran : opt.facts.threshold_above threshold values = ok result) :
    floor ≤ result.val ∧ result.val ≤ fixMax := by
  unfold opt.facts.threshold_above at ran
  rw [bind_eq_ok] at ran
  obtain ⟨start, found, loop⟩ := ran
  have initial := (WP.spec_ok start).mp (found ▸ FactsProofs.fix_max_spec)
  exact threshold_above_bounds thresholdFits ⟨initial ▸ within, le_of_eq initial⟩ loop

/-- The extracted widening loop stays within fixnum bounds and keeps every
value already covered by the input facts. -/
theorem local_widen_sound {old new result : witness.ValFact} {thresholds : Slice I64}
    (oldFit : FactWellFormed old) (newFit : FactWellFormed new)
    (widened : opt.facts.widen old new thresholds = ok result) :
    FactWellFormed result ∧
      opt.facts.leq old result = ok true ∧ opt.facts.leq new result = ok true := by
  obtain ⟨joined, run, coverOld, coverNew⟩ := FactsProofs.join_spec old new
  have fits := join_well_formed oldFit newFit run
  unfold opt.facts.widen at widened
  rw [run, bind_ok] at widened
  cases old <;> try (cases Result.ok_injective widened; exact ⟨fits, coverOld, coverNew⟩)
  case SmallInt ol oh =>
    cases joined <;> try (cases Result.ok_injective widened; exact ⟨fits, coverOld, coverNew⟩)
    case SmallInt nl nh =>
      change fixMin ≤ nl.val ∧ nl.val ≤ nh.val ∧ nh.val ≤ fixMax at fits
      simp only [bind_eq_ok] at widened
      obtain ⟨lo, lower, widened⟩ := widened
      have low : fixMin ≤ lo.val ∧ lo.val ≤ nl.val := by
        split at lower
        · exact threshold_below_sound le_rfl fits.1 lower
        · cases Result.ok_injective lower
          exact ⟨fits.1, le_rfl⟩
      have upper :
          ∃ hi : I64, nh.val ≤ hi.val ∧ hi.val ≤ fixMax ∧ result = .SmallInt lo hi := by
        split at widened
        · rw [bind_eq_ok] at widened
          obtain ⟨hi, found, eq⟩ := widened
          have bound := threshold_above_sound le_rfl fits.2.2 found
          exact ⟨hi, bound.1, bound.2, (Result.ok_injective eq).symm⟩
        · exact ⟨nh, le_rfl, fits.2.2, (Result.ok_injective widened).symm⟩
      obtain ⟨hi, top, max, rfl⟩ := upper
      have covers :
          opt.facts.leq (.SmallInt nl nh) (.SmallInt lo hi) = ok true := by
        rw [FactsProofs.leq_eq, Result.ok.injEq]
        change decide (lo.val ≤ nl.val ∧ nh.val ≤ hi.val) = true
        exact decide_eq_true ⟨low.2, top⟩
      exact ⟨⟨low.1, le_trans low.2 (le_trans fits.2.1 top), max⟩,
        FactsProofs.leq_trans _ _ _ coverOld covers, FactsProofs.leq_trans _ _ _ coverNew covers⟩

/-- Widening never invalidates a well-formed entry seed. This only depends on
the seed's bounds and therefore also holds during intermediate solver iterations. -/
theorem local_widen_preserves_seed {seed old new result : witness.ValFact} {thresholds : Slice I64}
    (seedFit : FactWellFormed seed) (covered : opt.facts.leq seed old = ok true)
    (widened : opt.facts.widen old new thresholds = ok result) :
    opt.facts.leq seed result = ok true := by
  obtain ⟨joined, run, coverOld, _coverNew⟩ := FactsProofs.join_spec old new
  have included := FactsProofs.leq_trans _ _ _ covered coverOld
  unfold opt.facts.widen at widened
  rw [run, bind_ok] at widened
  cases old <;> try (cases Result.ok_injective widened; exact included)
  case SmallInt ol oh =>
    cases joined <;> try (cases Result.ok_injective widened; exact included)
    case SmallInt nl nh =>
      rw [FactsProofs.leq_eq, Result.ok.injEq] at included
      cases seed <;> try (cases included)
      case SmallInt sl sh =>
        change decide (nl.val ≤ sl.val ∧ sh.val ≤ nh.val) = true at included
        obtain ⟨lower, upper⟩ := of_decide_eq_true included
        change fixMin ≤ sl.val ∧ sl.val ≤ sh.val ∧ sh.val ≤ fixMax at seedFit
        rw [bind_eq_ok] at widened
        obtain ⟨lo, atLo, widened⟩ := widened
        have low : lo.val ≤ sl.val := by
          split at atLo
          · exact (threshold_below_sound lower seedFit.1 atLo).2
          · exact (Result.ok_injective atLo) ▸ lower
        have high : ∃ hi : I64, sh.val ≤ hi.val ∧ result = .SmallInt lo hi := by
          split at widened
          · rw [bind_eq_ok] at widened
            obtain ⟨hi, atHi, eq⟩ := widened
            exact ⟨hi, (threshold_above_sound upper seedFit.2.2 atHi).1, (Result.ok_injective eq).symm⟩
          · exact ⟨nh, upper, (Result.ok_injective widened).symm⟩
        obtain ⟨hi, upper, rfl⟩ := high
        rw [FactsProofs.leq_eq, Result.ok.injEq]
        change decide (lo.val ≤ sl.val ∧ sh.val ≤ hi.val) = true
        exact decide_eq_true ⟨low, upper⟩

end BeamcProofs.Opt.FullPassSound.Fold
