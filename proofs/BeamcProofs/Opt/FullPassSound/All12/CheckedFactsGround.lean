import BeamcProofs.Opt.FullPassSound.Fold.InstalledEntry
import BeamcProofs.Opt.FullPassSound.Gvn.ReferencePaths
import BeamcProofs.Opt.FullPassSound.Gvn.Successors

/-! # Reusable Hypothesis-Discharge Lemmas for `CheckedFactsBridge` (`All12/CheckedFactsGround.lean`)

Provides general reusable lemmas to discharge structural and bounds hypotheses
of `CheckedFactsBridge` instantiations (`hseg`, `hedges`, `placed`, `resolver`,
`link`). -/

namespace BeamcProofs.Opt.FullPassSound.CheckedFactsGround

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open Spec FullMachine FullSsa Opt.Extracted

/-- Discharges `∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32`
from a single length evaluation `(do let g ← ssa.verify.build_segments f; ok g.slist.val.length) = ok n`
with `n < 2 ^ 32`. -/
theorem verifySegments_fit_of_len_eval {f : ssa.SsaFunction} {n : Nat}
    (heval : (do let graph ← ssa.verify.build_segments f; ok graph.slist.val.length) = ok n)
    (hfit : n < 2 ^ 32) :
    ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32 := by
  intro graph h
  simp only [h, Aeneas.Std.bind_ok] at heval
  cases Result.ok_injective heval
  exact hfit

/-- Discharges `∀ cfg, opt.cfg.build_seg f = ok cfg → Gvn.SegmentEdgesFit f cfg`
from a single length evaluation of the `build_seg` + `build_seg_loop2` edge buffer
with `n < 2 ^ 32`. -/
theorem segmentEdgesFit_of_len_eval {f : ssa.SsaFunction} {n : Nat}
    (heval : (do
      let cfg ← opt.cfg.build_seg f
      let cap ← (UScalar.cast .Usize cfg.total) + 1#usize
      let dedup ← opt.cfg.Dedup.new cap
      let (_, edges) ← opt.cfg.build_seg_loop2 f.blocks f.blocks.len cfg.seg_start cfg.ibase
        0#usize cfg.iseg (alloc.vec.Vec.with_capacity U32 cap)
        (alloc.vec.Vec.new U32) (UScalar.cast .U32 f.blocks.len) dedup
      ok edges.val.length) = ok n)
    (hfit : n < 2 ^ 32) :
    ∀ cfg, opt.cfg.build_seg f = ok cfg → Gvn.SegmentEdgesFit f cfg := by
  intro cfg hcfg cap dedup starts edges hcap hdedup hloop
  simp only [hcfg, hcap, hdedup, hloop, Aeneas.Std.bind_ok] at heval
  cases Result.ok_injective heval
  exact hfit

/-- For any single-function CoreSSA program (`core.functions.val = [f]`, `f.id = 0#u32`)
lowered via `CoreToFullSsa.program` with an exported entry at PC `pc`, constructs
`Gvn.ReferenceFunctionCode program f pc` together with `InstalledCodePlacement`,
`code.resolve = fun _ => none`, and `code.link = CoreToFullSsa.programLink core`. -/
theorem export_reference_code_of_single_fn
    {core : ssa.SsaProgram} {external : Exports} {program : FullSsa.Program}
    {f : ssa.SsaFunction} {m n arity pc : Nat}
    (hsingle : core.functions.val = [f])
    (hid : f.id.val = 0)
    (built : CoreToFullSsa.program (funIndex := none) core external = some program)
    (closed : Fold.FoldExternalEntries core external)
    (resolved : program.exports m n arity = .function pc) :
    ∃ code : Gvn.ReferenceFunctionCode program f pc,
      Fold.InstalledCodePlacement core f pc ∧
      code.resolve = (fun _ => none) ∧
      code.link = CoreToFullSsa.programLink (funIndex := none) core := by
  have hindexed : ∀ {index : Nat} {g : ssa.SsaFunction},
      core.functions.val[index]? = some g → g.id.val = index := by
    intro index g hg
    rw [hsingle] at hg
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
      subst hg
      exact hid
    | succ k => simp at hg
  obtain ⟨id, g, code, _, atFn, _, resolver, link, placed, _⟩ :=
    Fold.fold_export_code built closed hindexed resolved
  rw [hsingle] at atFn
  cases h : id.val with
  | zero =>
    simp only [h, List.getElem?_cons_zero, Option.some.injEq] at atFn
    subst atFn
    exact ⟨code, placed, resolver, link⟩
  | succ k =>
    simp [h] at atFn

end BeamcProofs.Opt.FullPassSound.CheckedFactsGround
