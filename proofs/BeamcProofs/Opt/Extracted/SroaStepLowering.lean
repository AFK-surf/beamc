import BeamcProofs.Opt.Extracted.SroaInstall
import BeamcProofs.Opt.Extracted.SroaPass
/-
  Each application of the production `sroa` pass starts from programs that
  lower.

  Along the actual plan sequence of `sroa`, every applied plan exposes its
  application (`AppliedOne`), and the program with the worker appended and
  the wrapper installed lowers whenever the program before the application
  lowers, under the static conditions of `installed_lowering`
  (`sroa_installed_lowering`). The caller edits that follow are the
  single-call edits of `AppliedOne.calls`.
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa

/-- The static conditions an application needs of the program before it. -/
structure ApplicationReady (p : ssa.SsaProgram) : Prop where
  fits : p.functions.val.length < 2 ^ 32
  exportsKnown : ∀ m n a id, (programLink (funIndex := none) p).exportId m n a = some id → id.val < p.functions.val.length
  entryArity : ∀ f ∈ p.functions.val, ∀ entry, f.blocks.val[0]? = some entry →
    entry.params.val.length = f.param_types.val.length ∧ entry.params.val.length < 2 ^ 32
  registers : ∀ f ∈ p.functions.val, RegisterParams f

/-- **Every production application installs a lowering program.** Along the
actual plan sequence of `sroa`, each plan step either leaves the program
unchanged or is an application whose program with the worker appended and
the wrapper installed lowers, whenever the program before it lowers and is
ready. -/
theorem sroa_installed_lowering {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {plans : Slice witness.SroaReturnPlan} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count : U32}
    (run : opt.sroa.sroa p facts plans visited wrappers = ok (count, q, updated, marked, more)) :
    ∃ callers : Callers, PlanSequence plans callers p plans.len q ∧
      ∀ {i : Usize} {before after : ssa.SsaProgram}, PlanStep plans callers i before after →
        after = before ∨ ∃ (fi : Usize) (arity : U32) (out : AppliedOne before after fi arity),
          ∀ {external : Exports} {source : Program}, ApplicationReady before →
            program (funIndex := none) before external = some source →
            ∃ target, program (funIndex := none) { before with functions := out.installed } external = some target := by
  obtain ⟨_, callers, _, sequence⟩ := production_sequence run
  refine ⟨callers, sequence, fun step => ?_⟩
  cases step with
  | skip same => exact .inl same
  | apply _ _ read _ accepted applied =>
    obtain ⟨candidate⟩ := candidate_sound accepted
    obtain ⟨out⟩ := apply_one_production read candidate applied
    refine .inr ⟨_, _, out, fun ready lowered => ?_⟩
    have originalIn := List.mem_of_getElem? out.originalAt
    exact out.installed_lowering ready.fits ready.exportsKnown
      (ready.entryArity _ originalIn) (ready.registers _ originalIn) lowered

end BeamcProofs.Opt.Extracted.Sroa
