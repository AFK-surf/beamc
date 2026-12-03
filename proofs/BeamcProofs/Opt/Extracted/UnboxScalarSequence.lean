import BeamcProofs.Opt.Extracted.UnboxRefinement
import BeamcProofs.Opt.Extracted.UnboxCompare

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)

/-- Intermediate programs and facts of a successful production unbox. The
first four count additions execute before float-parameter unboxing, so the
certificate also records success at that point in the extracted computation. -/
structure Sequence (p out : ssa.SsaProgram) (fi : Usize) (facts finalFacts : opt.facts.Facts)
    (count : U32) where
  ints : ssa.SsaProgram
  converted : ssa.SsaProgram
  squareRoot : ssa.SsaProgram
  truncated : ssa.SsaProgram
  compared : ssa.SsaProgram
  intFacts : opt.facts.Facts
  conversionFacts : opt.facts.Facts
  squareRootFacts : opt.facts.Facts
  truncFacts : opt.facts.Facts
  comparisonFacts : opt.facts.Facts
  nInt : U32
  nConversion : U32
  nSquareRoot : U32
  nTrunc : U32
  nComparison : U32
  nFloat : U32
  preFloatCount : U32
  intRun : opt.unbox.unbox_ints p fi facts = ok (nInt, ints, intFacts)
  conversionRun : opt.unbox.unbox_float_conv ints fi intFacts =
    ok (nConversion, converted, conversionFacts)
  squareRootRun : opt.unbox.unbox_sqrt converted fi conversionFacts =
    ok (nSquareRoot, squareRoot, squareRootFacts)
  truncRun : opt.unbox.unbox_trunc squareRoot fi squareRootFacts =
    ok (nTrunc, truncated, truncFacts)
  comparisonRun : opt.unbox.unbox_float_cmp truncated fi truncFacts =
    ok (nComparison, compared, comparisonFacts)
  preFloatSum : (do
    let a ← nInt + nConversion
    let b ← a + nSquareRoot
    let c ← b + nTrunc
    c + nComparison) = ok preFloatCount
  floatRun : opt.unbox.unbox_floats compared fi comparisonFacts = ok (nFloat, out, finalFacts)
  total : preFloatCount + nFloat = ok count

theorem production {p out : ssa.SsaProgram} {fi : Usize} {facts finalFacts : opt.facts.Facts}
    {count : U32} (run : opt.unbox.unbox p fi facts = ok (count, out, finalFacts)) :
    Nonempty (Sequence p out fi facts finalFacts count) := by
  unfold opt.unbox.unbox at run
  obtain ⟨⟨ni, pi, fi'⟩, integers, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨nc, pc, fc⟩, conversion, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨ns, ps, fs⟩, squareRoot, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨nt, pt, ft⟩, truncation, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨nq, pq, fq⟩, comparison, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨a, addedA, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨b, addedB, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨c, addedC, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨d, addedD, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨nf, pf, ff⟩, floats, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨n, summed, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  refine ⟨⟨pi, pc, ps, pt, pq, fi', fc, fs, ft, fq, ni, nc, ns, nt, nq, nf, d,
    integers, conversion, squareRoot, truncation, comparison, ?_, floats, summed⟩⟩
  simp only [addedA, addedB, addedC, addedD, bind_ok]

end BeamcProofs.Opt.Extracted.UnboxScalar
