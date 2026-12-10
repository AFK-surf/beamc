import BeamcProofs.Opt.Extracted.ForwardArmAlias
import BeamcProofs.Opt.Extracted.MergeBlocksLive
/-
  Resolved forwarding operands are never forwarded parameters.

  A forwarded block has one recorded incoming edge, an arm of another block.
  Each of its parameters is bound to the arm argument in the substitution
  table and every other value is fixed. A good value (in scope at a reachable
  point) that is a forwarded parameter is bound to a good argument whose
  rank, the shortest distance to its own block's entry, is strictly lower.
  `RewriteSubst.resolve_avoids` then shows that the production chase maps
  every good value to a value that is not a forwarded parameter.
-/

namespace BeamcProofs.Opt.Extracted.ForwardAlias

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc slot operand)
open MergeBlocksPreds
open MergeBlocksEntry

/-- `w` is a parameter of a forwarded block. -/
def ForwardedParam (f : ssa.SsaFunction) (fwd : Nat → Prop) (w : ssa.ValId) : Prop :=
  ∃ (b k : Nat) (blkB : ssa.SsaBlock), fwd b ∧ b < f.blocks.val.length ∧
    f.blocks.val[b]? = some blkB ∧ blkB.params.val[k]? = some w

/-- Parameter `v` of forwarded block `b` is bound to argument `w` of the arm
from block `o`. -/
def ArmBinding (f : ssa.SsaFunction) (fwd : Nat → Prop) (v w : ssa.ValId) : Prop :=
  ∃ (b o k : Nat) (blkO blkB : ssa.SsaBlock) (args : alloc.vec.Vec ssa.ValId),
    fwd b ∧ b < f.blocks.val.length ∧ o ≠ b ∧ f.blocks.val[o]? = some blkO ∧
    ArmTo blkO.term b args ∧ f.blocks.val[b]? = some blkB ∧
    blkB.params.val[k]? = some v ∧ args.val[k]? = some w

/-- The shape of a forwarding table. -/
structure ArmTable (f : ssa.SsaFunction) (fwd : Nat → Prop) (table : alloc.vec.Vec ssa.ValId) : Prop where
  length : table.val.length = f.val_types.val.length
  moved : ∀ (v w : ssa.ValId), table.val[v.val]? = some w → w ≠ v → ArmBinding f fwd v w
  bound : ∀ (b k : Nat) (blkB : ssa.SsaBlock) (p : ssa.ValId), fwd b → b < f.blocks.val.length →
    f.blocks.val[b]? = some blkB → blkB.params.val[k]? = some p →
    ∃ w, table.val[p.val]? = some w ∧ ArmBinding f fwd p w

/-- Every forwarded block is a non-entry block with one recorded incoming edge. -/
def SingleEntry (f : ssa.SsaFunction) (preds : alloc.vec.Vec U32) (fwd : Nat → Prop) : Prop :=
  ∀ c, fwd c → c < f.blocks.val.length → c ≠ 0 ∧ ∃ hb : c < preds.val.length, (preds.val[c]'hb).val = 1

open Classical in
/-- One more than the CFG distance of a forwarded parameter's block entry;
zero for every other value. -/
noncomputable def forwardRank {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (fwd : Nat → Prop) (w : ssa.ValId) : Nat :=
  if h : ForwardedParam f fwd w then dist (CfgSuccessor code.cfg) base (blockPc f base h.choose) + 1 else 0

section Live

variable {World : Type} {program : Program} {f : ssa.SsaFunction} {base : Nat} {fwd : Nat → Prop}
  {preds : alloc.vec.Vec U32}

private theorem rank_at (code : ReferenceFunctionCode program f base)
    (unique : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    {w : ssa.ValId} {b k : Nat} {blkB : ssa.SsaBlock} (forwarded : fwd b) (inside : b < f.blocks.val.length)
    (atB : f.blocks.val[b]? = some blkB) (param : blkB.params.val[k]? = some w) :
    forwardRank code fwd w = dist (CfgSuccessor code.cfg) base (blockPc f base b) + 1 := by
  have h : ForwardedParam f fwd w := ⟨b, k, blkB, forwarded, inside, atB, param⟩
  unfold forwardRank
  rw [dif_pos h]
  obtain ⟨k', blk', _, _, at', param'⟩ := h.choose_spec
  rw [params_owner unique at' atB (List.mem_of_getElem? param') (List.mem_of_getElem? param)]

/-- **Rank step.** A parameter of a forwarded block bound to `w`, which is a
parameter of block `b'`: the entry of `b'` is strictly closer to the
function entry than the reachable entry of the forwarded block. -/
theorem arm_binding_rank_lt (code : ReferenceFunctionCode program f base)
    (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (counted : opt.rewrite.pred_counts f = ok preds)
    {b o k : Nat} {blkO blkB : ssa.SsaBlock} {args : alloc.vec.Vec ssa.ValId}
    {w : ssa.ValId} (nonEntry : b ≠ 0) (hb : b < preds.val.length) (one : (preds.val[b]'hb).val = 1)
    (atO : f.blocks.val[o]? = some blkO) (arm : ArmTo blkO.term b args)
    (atB : f.blocks.val[b]? = some blkB) (arg : args.val[k]? = some w)
    (reach : Relation.ReflTransGen (CfgSuccessor code.cfg) base (blockPc f base b))
    {b' k' : Nat} {blkB' : ssa.SsaBlock} (atB' : f.blocks.val[b']? = some blkB')
    (param' : blkB'.params.val[k']? = some w) :
    dist (CfgSuccessor code.cfg) base (blockPc f base b') < dist (CfgSuccessor code.cfg) base (blockPc f base b) := by
  have bInside : b < f.blocks.val.length := by
    have := (pred_counts_hits counted).1; omega
  have entryAfterBase : blockPc f base b ≠ base := by
    have := CoreToFullSsa.blockPc_pos (f := f) (base := base) (Nat.pos_of_ne_zero nonEntry) (by omega)
    omega
  have shortest := dist_walk (Walk.of_reach reach)
  obtain ⟨d, previous, lengthIs, prior, step⟩ := shortest.last (Ne.symm entryAfterBase)
  obtain ⟨writes, edge⟩ := step
  have inside := walk_inside code.closed prior.reach
  have atTerm := (arm_entry_source code counted hb one atO arm.member inside edge).1
  subst atTerm
  have termDist := dist_le prior
  obtain ⟨_, _, once⟩ := single_incoming counted hb one atO arm.member
  obtain ⟨actual, _, lowered⟩ := terminator_code code atO
  obtain ⟨cond, yes, no, dEdge, rfl, dMember, _, arguments, lengths, _⟩ := arm_lowered arm once atB lowered
  let entry := code.entry.params.val
  have kParams : k < blkB.params.val.length := by
    rw [lengths]; exact (List.getElem?_eq_some_iff.mp arg).1
  obtain ⟨p, param⟩ : ∃ p, blkB.params.val[k]? = some p := ⟨_, List.getElem?_eq_getElem kParams⟩
  have argMember : operand entry w ∈ controlOperands (.condBr cond yes no) := by
    have pair : (slot entry p, operand entry w) ∈ dEdge.arguments := by
      rw [arguments]
      apply List.mem_map.mpr
      refine ⟨(p, w), ?_, rfl⟩
      exact List.mem_iff_getElem?.mpr ⟨k, by rw [List.getElem?_zip_eq_some]; exact ⟨param, arg⟩⟩
    simp only [controlOperands, List.mem_cons]
    exact .inr (List.mem_flatMap.mpr ⟨dEdge, dMember, List.mem_map.mpr ⟨_, pair, rfl⟩⟩)
  obtain ⟨writer, wSite, wDom⟩ := code.terminator_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits edgesFit atO lowered argMember
  have site' : ReferenceWriteSite f base w (blockPc f base b') :=
    ⟨b', 0, blkB', blkB'.params.val, atB', rfl, List.mem_of_getElem? param', rfl⟩
  have sameWriter := wSite.unique (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits) site'
  subst sameWriter
  by_cases different : blockPc f base b' = blockPc f base o + blkO.instrs.val.length
  · rw [different]
    omega
  · have closer := dist_lt_of_dominates prior.reach different wDom
    omega

/-- **Forwarding liveness.** The production resolved table never maps a value
in scope at a reachable point of the verified source to a forwarded parameter. -/
theorem forward_resolved_kept (code : ReferenceFunctionCode program f base)
    (accepted : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (counted : opt.rewrite.pred_counts f = ok preds) (single : SingleEntry f preds fwd)
    {table : alloc.vec.Vec ssa.ValId} (bindings : ArmTable f fwd table)
    (runtime : Runtime World) {resolved : Slice ssa.ValId}
    (resolving : opt.rewrite.resolve_subst table.slice = ok resolved)
    {v : ssa.ValId} (good : ReachableScope code v) {w : ssa.ValId} (rewrite : opt.ir.r v resolved = ok w) :
    ¬ ForwardedParam f fwd w := by
  have unique := verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits
  have sliceVal : table.slice.val = table.val := rfl
  have range : ∀ p, ForwardedParam f fwd p → p.val < table.slice.val.length := by
    rintro p ⟨b, k, blkB, _, _, atB, param⟩
    rw [sliceVal, bindings.length]
    exact (VerifyBounds.verify_code_value_bounds accepted _ (List.mem_of_getElem? atB)).1 p
      (List.mem_of_getElem? param)
  have fix : ∀ u u', table.slice.val[u.val]? = some u' → ¬ ForwardedParam f fwd u → u' = u := by
    intro u u' found kept
    by_contra moved
    obtain ⟨b, _, k, _, blkB, _, forwarded, inside, _, _, _, atB, param, _⟩ :=
      bindings.moved u u' found moved
    exact kept ⟨b, k, blkB, forwarded, inside, atB, param⟩
  have zero : ∀ u, ¬ ForwardedParam f fwd u → forwardRank code fwd u = 0 := by
    intro u kept
    unfold forwardRank
    rw [dif_neg kept]
  have step : ∀ p, ReachableScope code p → ForwardedParam f fwd p →
      ∃ u, table.slice.val[p.val]? = some u ∧ ReachableScope code u ∧
        forwardRank code fwd u < forwardRank code fwd p := by
    rintro p ⟨pc, reach, scope⟩ ⟨b, k, blkB, forwarded, inside, atB, param⟩
    obtain ⟨u, found, b', o, k', blkO, blkB', args, forwarded', inside', distinct, atO, arm,
      atB', param', arg⟩ := bindings.bound b k blkB p forwarded inside atB param
    have sameRow := params_owner unique atB atB' (List.mem_of_getElem? param) (List.mem_of_getElem? param')
    subst sameRow
    cases Option.some.inj (atB.symm.trans atB')
    obtain ⟨nonEntry, hb, one⟩ := single b forwarded inside
    have aliased := arm_value_alias code accepted fits edgesFit counted hb one nonEntry atO arm
      atB' distinct param' arg runtime
    refine ⟨u, found, ⟨pc, reach, aliased.inScope pc scope⟩, ?_⟩
    obtain ⟨writer, site, dominates⟩ := scope
    have pSite : ReferenceWriteSite f base p (blockPc f base b) :=
      ⟨b, 0, blkB, blkB.params.val, atB, rfl, List.mem_of_getElem? param, rfl⟩
    cases site.unique unique pSite
    have entryReach := reach_of_dominates reach dominates
    rw [rank_at code unique forwarded inside atB param]
    by_cases moved : ForwardedParam f fwd u
    · obtain ⟨b2, k2, blk2, forwarded2, inside2, at2, param2⟩ := moved
      rw [rank_at code unique forwarded2 inside2 at2 param2]
      have := arm_binding_rank_lt code accepted fits edgesFit counted nonEntry hb one atO arm atB arg
        entryReach at2 param2
      omega
    · rw [zero u moved]
      omega
  obtain ⟨length, kept⟩ := RewriteSubst.resolve_avoids (Good := ReachableScope code)
    (Moved := ForwardedParam f fwd) (rank := forwardRank code fwd) fix step zero range resolving
  have replaced := production_operand_replacement rewrite
  subst replaced
  unfold replacementId
  by_cases inside : v.val < table.slice.val.length
  · obtain ⟨u, found, _, uKept⟩ := kept v good inside
    rw [found]
    exact uKept
  · have outside : resolved.val[v.val]? = none := List.getElem?_eq_none (by omega)
    rw [outside]
    exact fun moved => inside (range v moved)

end Live

end BeamcProofs.Opt.Extracted.ForwardAlias
