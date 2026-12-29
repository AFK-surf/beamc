import BeamcProofs.Opt.Extracted.UnboxRefinement
import BeamcProofs.Opt.Extracted.UnboxCompare
import BeamcProofs.Opt.Extracted.TrivialPhisSteps

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

/-- Intermediate programs and facts of a successful production unbox. The
first four count additions execute before float-parameter unboxing, and
`eliminate_trivial_phis` runs on the selected function after float unboxing. -/
structure Sequence (p out : ssa.SsaProgram) (fi : Usize) (facts finalFacts : opt.facts.Facts)
    (count : U32) where
  ints : ssa.SsaProgram
  converted : ssa.SsaProgram
  squareRoot : ssa.SsaProgram
  truncated : ssa.SsaProgram
  compared : ssa.SsaProgram
  floated : ssa.SsaProgram
  floatedFn : ssa.SsaFunction
  finalFn : ssa.SsaFunction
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
  nTrivialPhis : U32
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
  floatRun : opt.unbox.unbox_floats compared fi comparisonFacts = ok (nFloat, floated, finalFacts)
  total : preFloatCount + nFloat = ok count
  floatedAt : floated.functions.val[fi.val]? = some floatedFn
  trivialPhisRun : opt.rewrite.eliminate_trivial_phis floatedFn finalFacts fi = ok (nTrivialPhis, finalFn)
  outEq : out = { floated with functions := floated.functions.set fi finalFn }

theorem Sequence.trivialPhisSteps {p out : ssa.SsaProgram} {fi : Usize}
    {facts finalFacts : opt.facts.Facts} {count : U32}
    (s : Sequence p out fi facts finalFacts count) :
    TrivialPhis.Steps finalFacts fi s.floatedFn s.finalFn :=
  TrivialPhis.production_steps s.trivialPhisRun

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
  obtain ⟨⟨sf, back⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inBounds, sfAt, rfl⟩ := vidx_mut_ok _ _ _ _ opened
  obtain ⟨⟨ntriv, sf1⟩, triv, run⟩ := (bind_eq_ok _ _ _).mp run
  have hok := Result.ok_injective run
  have hcount : n = count := congrArg Prod.fst hok
  have hout : { pf with functions := pf.functions.set fi sf1 } = out := congrArg (fun x => x.2.1) hok
  have hff : ff = finalFacts := congrArg (fun x => x.2.2) hok
  subst hcount; subst hff
  refine ⟨⟨pi, pc, ps, pt, pq, pf, sf, sf1, fi', fc, fs, ft, fq, ni, nc, ns, nt, nq, nf, ntriv, d,
    integers, conversion, squareRoot, truncation, comparison, ?_, floats, summed,
    by rw [List.getElem?_eq_getElem inBounds, sfAt], triv, hout.symm⟩⟩
  simp only [addedA, addedB, addedC, addedD, bind_ok]

end BeamcProofs.Opt.Extracted.UnboxScalar
