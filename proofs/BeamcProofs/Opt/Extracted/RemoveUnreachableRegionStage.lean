import BeamcProofs.Opt.Extracted.RemoveUnreachableRegion
import BeamcProofs.Opt.Extracted.RemoveUnreachableBridge

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.RemoveUnreachable

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa FullPassSound
open RemoveUnreachableConcrete
open TcoConcrete.TcoEnv (function_block_term_at)

section Linked

variable {p q : ssa.SsaProgram} {fi : Usize}
  {f g : ssa.SsaFunction} {external : Exports} {source target : Program}
  {layout : Layout f g} {wf : RuProgramWf p fi external}
  {atFn : p.functions.val[fi.val]? = some f}
  {replace : q = {p with functions := p.functions.set fi g}}
  {before : CoreToFullSsa.program p external = some source}
  {after : CoreToFullSsa.program q external = some target}

/-- Row placement is obtained from the two lowerings. The remaining static
checks select the supported retained sites and check linked table coordinates. -/
structure RegionInput (env : RuEnv layout wf atFn replace before after)
    (closed : ClosedCodeRegion source source) : Prop where
  sites : RegionSites layout env.base closed.inside
  exports : target.exports = (layout.regionPc env.base env.shiftPc).exports source.exports
  funs : target.funs = (layout.regionPc env.base env.shiftPc).closures source.funs

private theorem linked_site (env : RuEnv layout wf atFn replace before after)
    {closed : ClosedCodeRegion source source} (input : RegionInput env closed)
    {point : Point} (inside : closed.inside point) :
    ∃ before after : Term,
      (source.blocks point.modAtom)[point.pc]? = some (.control before) ∧
      (target.blocks point.modAtom)[layout.regionPc env.base env.shiftPc point.modAtom point.pc]? =
        some (.control after) ∧
      .control after = rewriteBlock (layout.regionPc env.base env.shiftPc point.modAtom) id (.control before) ∧
      RelocatedCodeRegion.RowLayout (layout.regionPc env.base env.shiftPc) point (.control before) := by
  obtain ⟨index, original, rfl, origin, reach, emptyS, supported⟩ := input.sites point inside
  obtain ⟨dense, output, _, mapped, placed, _, _, body, term⟩ := layout.retained origin reach
  have emptyT : output.instrs.val = [] := by
    have length := (remapped_instruction_rows body).1
    rw [emptyS] at length
    exact List.length_eq_zero_iff.mp (by simpa using length.symm)
  obtain ⟨beforeTerm, offsetS, lowerS, instrS, baseS⟩ :=
    function_block_term_at env.info.funcS env.origEntry_head origin
  obtain ⟨afterTerm, offsetT, lowerT, instrT, baseT⟩ :=
    function_block_term_at env.info.funcT env.outEntry_head placed
  have entry : env.outEntry.params.val = env.entry := congrArg alloc.vec.Vec.val env.entryParamsEq
  rw [entry] at lowerT
  obtain ⟨termEq, checked⟩ := relocated_term layout env.base env.shiftPc env.entry
    (wf.blocksBound f atFn) origin reach mapped placed emptyS emptyT term supported lowerS lowerT
  have pcS : env.base + (CoreToFullSsa.blockPc f env.base index - env.base +
      original.instrs.val.length) = CoreToFullSsa.blockPc f env.base index := by
    simp only [emptyS, List.length_nil, Nat.add_zero]
    exact Nat.add_sub_of_le baseS
  have pcT : env.base + (CoreToFullSsa.blockPc g env.base dense.val - env.base +
      output.instrs.val.length) = CoreToFullSsa.blockPc g env.base dense.val := by
    simp only [emptyT, List.length_nil, Nat.add_zero]
    exact Nat.add_sub_of_le baseT
  have sourceAt := env.info.placedS _ offsetS
  have targetAt := env.info.placedT _ offsetT
  rw [pcS, instrS] at sourceAt
  rw [pcT, instrT] at targetAt
  have moved := layout.regionPc_entry env.base env.shiftPc origin reach mapped
  exact ⟨beforeTerm, afterTerm, sourceAt, moved.symm ▸ targetAt, termEq, checked⟩

/-- Construct a relocated region using the dense rows of the actual pass and
the linked source and output arrays. -/
noncomputable def Layout.toRelocatedRegion (env : RuEnv layout wf atFn replace before after)
    (closed : ClosedCodeRegion source source) (input : RegionInput env closed) :
    RelocatedCodeRegion source target where
  reference := source
  closed := closed
  layout := layout.regionPc env.base env.shiftPc
  rows := by
    intro point inside
    obtain ⟨left, right, fromCode, toCode, eq, _⟩ := linked_site env input inside
    rw [fromCode, toCode, Option.map_some, eq]
  layout_checked := by
    intro point inside row atCode
    obtain ⟨left, _, fromCode, _, _, checked⟩ := linked_site env input inside
    cases Option.some.inj (atCode.symm.trans fromCode)
    exact checked
  exports := input.exports
  funs := input.funs

end Linked

/-- Choose the identity witness for the fast path. Otherwise build the
certificate from the layout and linked placement derived from this extracted
execution. No per-row execution proof is supplied by the caller. -/
theorem relocated_of_run {p q : ssa.SsaProgram} {fi : Usize}
    {f g : ssa.SsaFunction} {external : Exports} {source target : Program}
    (wf : RuProgramWf p fi external) (atFn : p.functions.val[fi.val]? = some f)
    (replace : q = {p with functions := p.functions.set fi g})
    (run : opt.rewrite.remove_unreachable f = ok g)
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program q external = some target)
    (closed : ClosedCodeRegion source source)
    (checked : ∀ (layout : Layout f g) (env : RuEnv layout wf atFn replace before after),
      RegionInput env closed) :
    ∃ region : RelocatedCodeRegion source target, region.closed.inside = closed.inside := by
  rcases production_layout run with rfl | ⟨⟨layout⟩⟩
  · rw [set_same_function atFn replace] at after
    cases Option.some.inj (before.symm.trans after)
    exact ⟨RelocatedCodeRegion.of_closed closed, rfl⟩
  · obtain ⟨info⟩ := layout_replaceInfo wf atFn replace before after layout
    let env : RuEnv layout wf atFn replace before after := .mkOfInfo info
    exact ⟨Layout.toRelocatedRegion env closed (checked layout env), rfl⟩

end BeamcProofs.Opt.Extracted.RemoveUnreachable
