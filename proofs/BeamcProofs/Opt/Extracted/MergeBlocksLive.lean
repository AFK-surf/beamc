import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.Extracted.MergeBlocksRank
import BeamcProofs.Opt.Extracted.ResolveAvoids
/-
  Resolved merge operands are never parameters of absorbed rows.

  A value is good when it is in scope at a reachable point of the reference
  CFG. A good parameter of an absorbed row is bound to a good argument whose
  rank (shortest distance to its row's entry) is strictly lower, and every
  other value is fixed by the table. `RewriteSubst.resolve_avoids` then shows
  that the production chase of `resolve_subst` maps every good value to a
  value that is not an absorbed parameter.
-/

namespace BeamcProofs.Opt.Extracted.MergeBlocksEntry

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)

/-- `w` is a parameter of an absorbed row. -/
def AbsorbedParam (f : ssa.SsaFunction) (chains : Nat → List Nat) (w : ssa.ValId) : Prop :=
  ∃ (b k : Nat) (blkB : ssa.SsaBlock), chains b = [] ∧ b < f.blocks.val.length ∧
    f.blocks.val[b]? = some blkB ∧ blkB.params.val[k]? = some w

/-- `v` is in scope at a reachable point of the reference CFG. -/
def ReachableScope {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (v : ssa.ValId) : Prop :=
  ∃ pc, Relation.ReflTransGen (CfgSuccessor code.cfg) base pc ∧ ReferenceValueInScope code v pc

open Classical in
/-- The rank of an absorbed parameter is one more than the CFG distance of
its row's entry; every other value has rank zero. -/
noncomputable def absorbedRank {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (chains : Nat → List Nat) (w : ssa.ValId) : Nat :=
  if h : AbsorbedParam f chains w then dist (CfgSuccessor code.cfg) base (blockPc f base h.choose) + 1 else 0

section Live

variable {World : Type} {program : Program} {f output : ssa.SsaFunction} {count : U32} {base : Nat}
  {chains : Nat → List Nat}

private theorem rank_at (code : ReferenceFunctionCode program f base)
    (unique : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    {w : ssa.ValId} {b k : Nat} {blkB : ssa.SsaBlock} (empty : chains b = []) (inside : b < f.blocks.val.length)
    (atB : f.blocks.val[b]? = some blkB) (param : blkB.params.val[k]? = some w) :
    absorbedRank code chains w = dist (CfgSuccessor code.cfg) base (blockPc f base b) + 1 := by
  have h : AbsorbedParam f chains w := ⟨b, k, blkB, empty, inside, atB, param⟩
  unfold absorbedRank
  rw [dif_pos h]
  obtain ⟨k', blk', _, _, at', param'⟩ := h.choose_spec
  rw [params_owner unique at' atB (List.mem_of_getElem? param') (List.mem_of_getElem? param)]

/-- **Merge liveness.** The production resolved table never maps a value in
scope at a reachable point of the verified source to a parameter of an
absorbed row. -/
theorem merge_resolved_kept (code : ReferenceFunctionCode program f base)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (run : opt.rewrite.merge_blocks f = ok (count, output)) (plan : MergeBlocks.Output f output count)
    (held : Spliced f plan.preds plan.rows chains) (bindings : TableBindings f chains plan.table)
    (runtime : Runtime World) {resolved : Slice ssa.ValId}
    (resolving : opt.rewrite.resolve_subst plan.table.slice = ok resolved)
    {v : ssa.ValId} (good : ReachableScope code v) {w : ssa.ValId} (rewrite : opt.ir.r v resolved = ok w) :
    ¬ AbsorbedParam f chains w := by
  have unique := verified_unique_destinations accepted fits
  have sliceVal : plan.table.slice.val = plan.table.val := rfl
  have range : ∀ p, AbsorbedParam f chains p → p.val < plan.table.slice.val.length := by
    rintro p ⟨b, k, blkB, _, _, atB, param⟩
    rw [sliceVal, bindings.length]
    exact (BeamcProofs.Opt.Preserve.value_bounds_of_facts accepted _ (List.mem_of_getElem? atB)).1 p
      (List.mem_of_getElem? param)
  have fix : ∀ u u', plan.table.slice.val[u.val]? = some u' → ¬ AbsorbedParam f chains u → u' = u := by
    intro u u' found kept
    by_contra moved
    obtain ⟨b, _, k, _, blkB, _, _, empty, inside, _, _, _, _, atB, param, _⟩ :=
      bindings.moved u u' found moved
    exact kept ⟨b, k, blkB, empty, inside, atB, param⟩
  have zero : ∀ u, ¬ AbsorbedParam f chains u → absorbedRank code chains u = 0 := by
    intro u kept
    unfold absorbedRank
    rw [dif_neg kept]
  have step : ∀ p, ReachableScope code p → AbsorbedParam f chains p →
      ∃ u, plan.table.slice.val[p.val]? = some u ∧ ReachableScope code u ∧
        absorbedRank code chains u < absorbedRank code chains p := by
    rintro p ⟨pc, reach, scope⟩ ⟨b, k, blkB, empty, inside, atB, param⟩
    obtain ⟨u, found, b', o, k', blkO, blkB', target, args, empty', inside', distinct, atO, jump, named,
      atB', param', arg⟩ := bindings.bound b k blkB p empty inside atB param
    have sameRow := params_owner unique atB atB' (List.mem_of_getElem? param) (List.mem_of_getElem? param')
    subst sameRow
    cases Option.some.inj (atB.symm.trans atB')
    obtain ⟨nonEntry, hb, one⟩ := held.absorbed_one inside empty
    have aliased := merge_value_alias code accepted fits edgesFit run plan.predCounts hb one nonEntry atO jump
      named atB' distinct param' arg runtime
    refine ⟨u, found, ⟨pc, reach, aliased.inScope pc scope⟩, ?_⟩
    -- The entry of `b` is reachable: it is the write site of `p`.
    obtain ⟨writer, site, dominates⟩ := scope
    have pSite : ReferenceWriteSite f base p (blockPc f base b) :=
      ⟨b, 0, blkB, blkB.params.val, atB, rfl, List.mem_of_getElem? param, rfl⟩
    cases site.unique unique pSite
    have entryReach := reach_of_dominates reach dominates
    rw [rank_at code unique empty inside atB param]
    by_cases moved : AbsorbedParam f chains u
    · obtain ⟨b2, k2, blk2, empty2, inside2, at2, param2⟩ := moved
      rw [rank_at code unique empty2 inside2 at2 param2]
      have := binding_rank_lt code accepted fits edgesFit plan held empty inside atO jump named atB arg
        entryReach at2 param2
      omega
    · rw [zero u moved]
      omega
  obtain ⟨length, kept⟩ := RewriteSubst.resolve_avoids (Good := ReachableScope code)
    (Moved := AbsorbedParam f chains) (rank := absorbedRank code chains) fix step zero range resolving
  have replaced := production_operand_replacement rewrite
  subst replaced
  unfold replacementId
  by_cases inside : v.val < plan.table.slice.val.length
  · obtain ⟨u, found, _, uKept⟩ := kept v good inside
    rw [found]
    exact uKept
  · have outside : resolved.val[v.val]? = none := List.getElem?_eq_none (by omega)
    rw [outside]
    exact fun moved => inside (range v moved)

/-- The production entry point: a run of `merge_blocks` on a verified
function has chains for its rows and table such that every operand in
reachable scope resolves to a value that is not an absorbed parameter. -/
theorem merge_blocks_live (code : ReferenceFunctionCode program f base)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (run : opt.rewrite.merge_blocks f = ok (count, output)) (runtime : Runtime World) :
    ∃ (plan : MergeBlocks.Output f output count) (chains : Nat → List Nat),
      Spliced f plan.preds plan.rows chains ∧ TableBindings f chains plan.table ∧
      ∀ resolved : Slice ssa.ValId, opt.rewrite.resolve_subst plan.table.slice = ok resolved →
        ∀ v, ReachableScope code v → ∀ w, opt.ir.r v resolved = ok w → ¬ AbsorbedParam f chains w := by
  obtain ⟨plan⟩ := MergeBlocks.production_output run
  obtain ⟨chains, held, bindings⟩ := MergeBlocks.Output.spliced_bindings plan accepted fits
  exact ⟨plan, chains, held, bindings, fun _ resolving _ good _ rewrite =>
    merge_resolved_kept code accepted fits edgesFit run plan held bindings runtime resolving good rewrite⟩

end Live

end BeamcProofs.Opt.Extracted.MergeBlocksEntry
