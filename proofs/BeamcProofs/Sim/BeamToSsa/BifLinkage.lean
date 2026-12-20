import BeamcProofs.Sim.BeamToSsa.LiftVisibleExports

/-!
# A linkage whose builtins are the compiler's BIF-first table

`BifFirstExactN link names` (the headline's `LoadsImage.bifTable`, `R-RT-BIFTABLE`) says that the
linkage's builtins are exactly the names the compiler's extracted BIF-first predicate accepts
(`BifFirstN`: `ssa::bifs::resolves_to_bif` or `abi_names::is_closed_world_override`, the two
disjuncts of `ssa::bifs::bif_first`), `erlang:apply/2,3` aside. The premise stays universally
quantified in the headline; `bifLinkage names` instantiates it for every atom table, so it is not
vacuous, and `APPLY-CALLEE-AGREE` can name the linkage it reads.

The builtins beamrt registers beyond that table (the fallback class: registered, not BIF first,
reached only when the program exports no such function) have no definition here: they are a
runtime fact of `R-RT-BIFTABLE`, measured against OTP 29.1.2 by `scripts/bif-resolution.py`.
-/

namespace BeamcProofs.Sim.BeamToSsa.BifLinkage

open LiftVisibleExports

/-- The linkage over `names` whose builtins are the BIF-first names other than
`erlang:apply/2,3` and the OTP boot export-first names, decided classically from the extracted predicate. -/
noncomputable def bifLinkage (names : List String) : Frontend.Linkage where
  names := names
  builtin m f a := open Classical in
    decide (BifFirstN names m f a ∧ ¬ ApplyNameN names m f a ∧ ¬ BootFirstN names m f a)

/-- `bifLinkage names` meets the headline's BIF-table premise over its own atom table. -/
theorem bifFirstExactN_bifLinkage (names : List String) :
    BifFirstExactN (bifLinkage names) (bifLinkage names).names := by
  intro m f a
  simp only [bifLinkage, decide_eq_true_eq]

end BeamcProofs.Sim.BeamToSsa.BifLinkage
