import BeamcProofs.Opt.FullPassSound.All12.SpecLoopRefinement
import BeamcProofs.Opt.FullPassSound.All12.CbvEvalHelpers

/-! # Zero-Hypothesis Ground Discharge for `CheckedFactsBridge` (`All12/CheckedFactsGround.lean`)

Provides general reusable lemmas to discharge all 5 remaining structural/bounds
hypotheses of `CheckedFactsBridge` instantiations (`hseg`, `hedges`, `placed`,
`resolver`, `link`) and applies them to `bumpBeforeProg` / `bumpBeforeFn` to
produce the **zero-external-hypothesis ground theorem**
`bump_checked_facts_bridge_ground`.

Placed in a dedicated lightweight module downstream of `SpecLoopRefinement` so
none of `CheckedFactsBridge.lean` or the pre-existing heavy `*Cbv` modules are
invalidated. -/

namespace BeamcProofs.Opt.FullPassSound.CheckedFactsGround

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open Frontend Spec FullMachine FullSsa Opt.Extracted
open BeamcProofs.Opt.FullPassSound.CheckedFactsBridge
open BeamcProofs.Opt.FullPassSound.SpecLoopCheckedFactsCbv
open BeamcProofs.Opt.FullPassSound.SpecLoopRefinement

/-! ## Section 1: General Reusable Hypothesis-Discharge Lemmas -/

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
    (built : CoreToFullSsa.program core external = some program)
    (closed : Fold.FoldExternalEntries core external)
    (resolved : program.exports m n arity = .function pc) :
    ∃ code : Gvn.ReferenceFunctionCode program f pc,
      Fold.InstalledCodePlacement core f pc ∧
      code.resolve = (fun _ => none) ∧
      code.link = CoreToFullSsa.programLink core := by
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

/-! ## Section 2: Concrete Segment/Edge-Length Evaluations on 5-Block `bumpBeforeFn` -/

section CbvEvals

set_option maxHeartbeats 80000000
set_option cbv.maxSteps 2000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
  System.Platform.numBits U32.max Usize.max Slice.clone alloc.vec.Vec.extend_from_slice
  Aeneas.Std.instDecidableEqIScalar_1 Aeneas.Std.instDecidableEqUScalar_1 Aeneas.Std.Option.ofResult
attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail
  CbvEvalHelpers.sliceClone CbvEvalHelpers.extendFromSlice
  CbvEvalHelpers.pureEq CbvEvalHelpers.bindTcEq CbvEvalHelpers.monadBindOk
  CbvEvalHelpers.usizeMax CbvEvalHelpers.u32Max CbvEvalHelpers.scalarMax CbvEvalHelpers.scalarSize
  CbvEvalHelpers.intMax CbvEvalHelpers.intMin
  CbvEvalHelpers.isizeNumBits CbvEvalHelpers.i64NumBits CbvEvalHelpers.i32NumBits
  CbvEvalHelpers.i16NumBits CbvEvalHelpers.i8NumBits CbvEvalHelpers.i128NumBits
  CbvEvalHelpers.usizeNumBits CbvEvalHelpers.u64NumBits CbvEvalHelpers.u32NumBits
  CbvEvalHelpers.u16NumBits CbvEvalHelpers.u8NumBits CbvEvalHelpers.u128NumBits
  CbvEvalHelpers.iScalarDecEq CbvEvalHelpers.uScalarDecEq
  CbvEvalHelpers.optionOfResultOk CbvEvalHelpers.optionOfResultFail

open Lean Meta in
local cbv_simproc ↓ resolveW6zGroundBits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc ↓ resolveW6zGroundBitsProj ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

private theorem bumpBeforeFn_verifySegments_len_eval :
    (do let graph ← ssa.verify.build_segments bumpBeforeFn
        ok graph.slist.val.length) = ok 6 := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

private theorem bumpBeforeFn_segEdges_len_eval :
    (do
      let cfg ← opt.cfg.build_seg bumpBeforeFn
      let cap ← (UScalar.cast .Usize cfg.total) + 1#usize
      let dedup ← opt.cfg.Dedup.new cap
      let (_, edges) ← opt.cfg.build_seg_loop2 bumpBeforeFn.blocks bumpBeforeFn.blocks.len
        cfg.seg_start cfg.ibase 0#usize cfg.iseg
        (alloc.vec.Vec.with_capacity U32 cap) (alloc.vec.Vec.new U32)
        (UScalar.cast .U32 bumpBeforeFn.blocks.len) dedup
      ok edges.val.length) = ok 6 := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end CbvEvals

/-! ## Section 3: Zero-External-Hypothesis Ground Theorem -/

/-- Exact `ssa.verify.build_segments` edge bound for `bumpBeforeFn` (zero external hypotheses). -/
theorem bumpBeforeFn_verifySegments_fit :
    ∀ graph, ssa.verify.build_segments bumpBeforeFn = ok graph →
      graph.slist.val.length < 2 ^ 32 :=
  verifySegments_fit_of_len_eval bumpBeforeFn_verifySegments_len_eval (by decide)

/-- Exact `Gvn.SegmentEdgesFit` bound for `bumpBeforeFn` (zero external hypotheses). -/
theorem bumpBeforeFn_segmentEdgesFit :
    ∀ cfg, opt.cfg.build_seg bumpBeforeFn = ok cfg → Gvn.SegmentEdgesFit bumpBeforeFn cfg :=
  segmentEdgesFit_of_len_eval bumpBeforeFn_segEdges_len_eval (by decide)

/-- **Zero-external-hypothesis ground `CheckedFactsBridge` theorem** for `m:bump/1`
(`bumpBeforeProg` / `bumpBeforeFn` / `bumpCheckedFacts`):
constructs the concrete `ReferenceFunctionCode` at PC `0`, closes `InstalledCodePlacement`,
`resolve`, `link`, `SegmentEdgesFit`, and `verify.build_segments` edge bounds, and
derives `FactsWellFormed`, `CallDestinationFacts`, `ValueFacts`, and
`RawOverflowHasUnknownFact` for every `Runtime World` with **zero** remaining hypotheses. -/
theorem bump_checked_facts_bridge_ground {World : Type} (runtime : Runtime World) :
    ∃ code : Gvn.ReferenceFunctionCode bumpBeforeFullSsa bumpBeforeFn 0,
      Fold.InstalledCodePlacement bumpBeforeProg bumpBeforeFn 0 ∧
      code.resolve = (fun _ => none) ∧
      code.link = CoreToFullSsa.programLink bumpBeforeProg ∧
      Fold.FactsWellFormed bumpCheckedFacts ∧
      Fold.CallDestinationFacts code runtime 0#usize bumpCheckedFacts.rets ∧
      Fold.ValueFacts (Fold.ReferenceSlotValues code runtime 0#usize) bumpCheckedFacts.vals ∧
      Fold.RawOverflowHasUnknownFact code runtime 0#usize bumpCheckedFacts := by
  have hclosed : Fold.FoldExternalEntries bumpBeforeProg bumpExternal :=
    Fold.FoldExternalEntries.of_builtin_or_missing (fun _ _ _ => Or.inr rfl)
  have hexp : bumpBeforeFullSsa.exports 25 26 1 = .function 0 := by
    simp [bumpBeforeFullSsa_exports_eq]
  obtain ⟨code, placed, resolver, link⟩ :=
    export_reference_code_of_single_fn (f := bumpBeforeFn)
      rfl rfl bumpBeforeProg_lower hclosed hexp
  have ⟨hwf, hrets, hvals, hovf⟩ :=
    bump_checked_facts_bridge_witness runtime
      bumpBeforeFn_segmentEdgesFit bumpBeforeFn_verifySegments_fit
      placed resolver link
  exact ⟨code, placed, resolver, link, hwf, hrets, hvals, hovf⟩

end BeamcProofs.Opt.FullPassSound.CheckedFactsGround
