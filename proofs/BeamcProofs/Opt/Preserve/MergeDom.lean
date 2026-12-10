import BeamcProofs.Opt.Preserve.ScheduleDom
import BeamcProofs.Opt.Preserve.DceSwitch
import BeamcProofs.Opt.Preserve.DceTermUses
import BeamcProofs.Opt.Preserve.SegEdges
import BeamcProofs.Opt.Extracted.MergeBlocksTable
import BeamcProofs.Opt.Extracted.MergeBlocksAbsorbed
import BeamcProofs.Opt.Extracted.ResolveAvoids
/-
  The substitution table of `merge_blocks` moves uses to values that dominate them.

  `merge_blocks` binds each parameter `v` of an absorbed block `b` to the argument `w` that the
  single `Jump` into `b` passes for it, and rewrites every use of `v` to the resolved
  representative of `w`. The verifier accepts the rewritten use only if `w`'s definition lies
  on every entry walk to it. This holds when `b` is reachable: the only segment edge into
  `b`'s base leaves the terminator of its predecessor `o`, where `w` is used, so `w`'s
  definition lies on every walk to `b`, hence on every walk to a use of `v`.

  Reachability is needed. With `block1` unreachable,
  `block1: Jump block2 [p2]` where `p2` is a parameter of `block2` (and `block1` is the only
  predecessor of `block2`) binds `p2 ↦ p2`: the merged block uses `p2` after dropping its only
  definition. `remove_unreachable` runs before `merge_blocks` and establishes `AllReachable`.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.Extracted.MergeBlocksPreds (sideExit exitTargets armTargets blockTargets
  armTargets_eq armTargets_jump)
open BeamcProofs.Opt.Extracted.MergeBlocksEntry (AbsorbedBinding TableBindings Spliced absorbed)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions verifierTerminatorUses)

/-! ### Terminator targets are arms -/

theorem termTarget_listed {term : ssa.SsaTerm} {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (run : opt.ir.term_arms term (alloc.vec.Vec.new _) = ok arms) {t : ssa.BlockId}
    (ht : t ∈ termTargets term) : ∃ arm args, (arm, t, args) ∈ referenceArmsAll term := by
  cases term with
  | Jump d a =>
    simp only [termTargets, List.mem_singleton] at ht
    subst ht
    exact ⟨opt.ir.ARM_JUMP, a, by simp [referenceArmsAll]⟩
  | Branch c y ys n ns =>
    simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨opt.ir.ARM_THEN, ys, by simp [referenceArmsAll]⟩
    · exact ⟨opt.ir.ARM_ELSE, ns, by simp [referenceArmsAll]⟩
  | Switch v k cs d da =>
    have fits := switch_arms_fit run
    simp only [termTargets, List.mem_append, List.mem_map, List.mem_singleton] at ht
    rcases ht with ⟨c, hc, rfl⟩ | rfl
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact ⟨_, _, switch_case_listed fits hi⟩
    · exact ⟨_, _, switch_default_listed fits⟩
  | _ => simp [termTargets] at ht

theorem termTarget_arm {term : ssa.SsaTerm} {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (run : opt.ir.term_arms term (alloc.vec.Vec.new _) = ok arms) {t : ssa.BlockId}
    (ht : t ∈ termTargets term) : t.val ∈ armTargets term := by
  obtain ⟨arm, args, mem⟩ := termTarget_listed run ht
  have listed := (listed_reference_arm_all run).mpr ⟨args, mem⟩
  rw [armTargets_eq run]
  exact List.mem_map.mpr ⟨_, listed, rfl⟩

/-! ### The segment edges into an absorbed block -/

theorem blockBase_inj {f : ssa.SsaFunction} {b b' : Nat} (hb : b < f.blocks.val.length)
    (hb' : b' < f.blocks.val.length) (h : blockBase f b = blockBase f b') : b = b' :=
  block_of_node hb hb' (x := 0) (x' := 0) (Nat.zero_le _) (Nat.zero_le _) (by simpa using h)

/-- The end node of block `o` (its terminator segment). -/
def termSeg (f : ssa.SsaFunction) (o : Nat) (ho : o < f.blocks.val.length) : Nat :=
  blockBase f o + segOffset f.blocks.val[o].instrs.val f.blocks.val[o].instrs.val.length

/-- If no block but `o` names `b`, and `o` names it only through its terminator, the only
segment edge into `b`'s base leaves `o`'s terminator segment. -/
theorem entry_edge_unique {f : ssa.SsaFunction} {G : ssa.verify.SegGraph}
    (run : ssa.verify.build_segments f = ok G) (rows : RowsFit f.blocks.val)
    (armsOk : ∀ blk ∈ f.blocks.val, ∃ arms, opt.ir.term_arms blk.term (alloc.vec.Vec.new _) = ok arms)
    {b o : Nat} (hb : b < f.blocks.val.length) (ho : o < f.blocks.val.length)
    (others : ∀ x blk, f.blocks.val[x]? = some blk → x ≠ o → b ∉ blockTargets blk)
    (noExit : b ∉ exitTargets f.blocks.val[o])
    {src : Nat} (he : SegmentEdge G src (blockBase f b)) : src = termSeg f o ho := by
  obtain ⟨b', hb', ⟨s, hs, hsrc, hd⟩ | ⟨k, hk, t, het, ht, hsrc, hd⟩ | ⟨t, htm, ht, hsrc, hd⟩⟩ :=
    segment_edge_cases run rows he
  · exact absurd (hd.trans (by rw [hsrc])).symm (mid_ne_blockBase hb' hs hb)
  · have htb : t.val = b := (blockBase_inj ht hb hd.symm)
    have exit : b ∈ exitTargets f.blocks.val[b'] := by
      unfold exitTargets
      refine List.mem_filterMap.mpr ⟨_, List.getElem_mem hk, ?_⟩
      have : sideExit (f.blocks.val[b'].instrs.val[k]) = edgeOf (f.blocks.val[b'].instrs.val[k]) := by
        cases f.blocks.val[b'].instrs.val[k] <;> rfl
      rw [this, het]; simp [htb]
    by_cases same : b' = o
    · subst same; exact (noExit exit).elim
    · exact (others b' _ (List.getElem?_eq_getElem hb') same
        (List.mem_append_left _ exit)).elim
  · have htb : t.val = b := (blockBase_inj ht hb hd.symm)
    by_cases same : b' = o
    · subst same; exact hsrc
    · obtain ⟨arms, hrun⟩ := armsOk _ (List.getElem_mem hb')
      have arm := termTarget_arm hrun htm
      rw [htb] at arm
      exact (others b' _ (List.getElem?_eq_getElem hb') same (List.mem_append_right _ arm)).elim

/-! ### One binding -/

/-- Precedence of a value given by its index. -/
def PrecedesIdx (f : ssa.SsaFunction) (G : ssa.verify.SegGraph) (defs : ssa.verify.Defs)
    (a : Nat) (node : Std.U32) (pos : Std.I64) : Prop :=
  ∃ (hv : a < defs.node.val.length) (hp : a < defs.pos.val.length),
    SsaDefSite f G a defs.node.val[a] defs.pos.val[a] ∧
    (∀ path, SegmentWalk G node.val path → defs.node.val[a].val ∈ path) ∧
    (defs.node.val[a] = node → defs.pos.val[a].val < pos.val)

theorem precedes_eq_at {f : ssa.SsaFunction} {G : ssa.verify.SegGraph} {defs : ssa.verify.Defs}
    {v : ssa.ValId} {node : Std.U32} {pos : Std.I64} :
    Precedes f G defs v node pos = PrecedesIdx f G defs v.val node pos := rfl

/-- The facts read off a verified function at its own segment graph and definition table. -/
theorem facts_at {f : ssa.SsaFunction} (h : VerifiedFacts f) {G : ssa.verify.SegGraph}
    {defs : ssa.verify.Defs} (run : ssa.verify.build_segments f = ok G)
    (hcol : ssa.verify.collect_defs f G = ok (some defs)) : UsesPrecede f G defs := by
  obtain ⟨G0, defs0, run0, hcol0, _, uses⟩ := h.dom
  cases Result.ok_injective (run0.symm.trans run)
  have := Result.ok_injective (hcol0.symm.trans hcol)
  cases Option.some.inj this
  exact uses

/-- An argument of `o`'s `Jump` is preceded at `o`'s terminator segment. -/
theorem arg_precedes {f : ssa.SsaFunction} (h : VerifiedFacts f) (rows : RowsFit f.blocks.val)
    {G : ssa.verify.SegGraph} {defs : ssa.verify.Defs} (run : ssa.verify.build_segments f = ok G)
    (hcol : ssa.verify.collect_defs f G = ok (some defs))
    {o k : Nat} (ho : o < f.blocks.val.length)
    {target : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    (jump : f.blocks.val[o].term = .Jump target args) {w : ssa.ValId} (arg : args.val[k]? = some w) :
    ∃ (nodeO : Std.U32) (posO : Std.I64), nodeO.val = termSeg f o ho ∧
      Precedes f G defs w nodeO posO := by
  have spec := build_segments_sound (so_instr_sum_lt rows) run
  have uses := facts_at h run hcol
  have hoBound : o < 2 ^ UScalarTy.Usize.numBits := by
    have := f.blocks.property; scalar_tac
  let oU : Std.Usize := UScalar.ofNatCore o hoBound
  have hov : oU.val = o := UScalar.ofNatCore_val_eq hoBound
  have hoU : oU.val < f.blocks.val.length := hov ▸ ho
  obtain ⟨tuses, nodeO, htu, hnode, hpre⟩ := (uses oU hoU).1
  have nodeOv := spec.term_node_val oU hoU nodeO hnode
  simp only [hov] at nodeOv htu
  have tuv := verify_term_uses_eq htu
  rw [jump] at tuv
  have wmem : w ∈ tuses.val := by
    rw [tuv]
    simp only [verifierTerminatorUses]
    exact List.mem_of_getElem? arg
  exact ⟨nodeO, _, nodeOv, hpre w wmem⟩

/-- A parameter of block `b` is defined at `b`'s base. -/
theorem param_node {f : ssa.SsaFunction} (rows : RowsFit f.blocks.val)
    {G : ssa.verify.SegGraph} {defs : ssa.verify.Defs} (run : ssa.verify.build_segments f = ok G)
    (hcol : ssa.verify.collect_defs f G = ok (some defs)) {b k : Nat} (hb : b < f.blocks.val.length)
    {v : ssa.ValId} (param : f.blocks.val[b].params.val[k]? = some v)
    {node : Std.U32} {pos : Std.I64} (hv : Precedes f G defs v node pos) :
    ∃ hvn : v.val < defs.node.val.length, (defs.node.val[v.val]'hvn).val = blockBase f b := by
  have spec := build_segments_sound (so_instr_sum_lt rows) run
  have fits : FullPassSound.Gvn.instructionCount f.blocks.val < 2 ^ 32 := so_instr_sum_lt rows
  obtain ⟨distinct, _⟩ := FullPassSound.Gvn.collect_defs_layout
    (FullPassSound.Gvn.verifier_definition_nodes_fit run fits) hcol
  obtain ⟨hvn, _, siteV, _⟩ := hv
  obtain ⟨l, dl, sl⟩ := site_loc siteV
  have dparam : DefinedAt f v.val (.param b) :=
    ⟨hb, v, List.mem_of_getElem? param, rfl⟩
  cases definedAt_unique distinct dl dparam
  exact ⟨hvn, (site_param_vals spec sl hb).1⟩

theorem blockBase_ne_zero {f : ssa.SsaFunction} {b : Nat} (hb : b < f.blocks.val.length)
    (b0 : b ≠ 0) : blockBase f b ≠ 0 := by
  intro e
  have h0 : 0 < f.blocks.val.length := by omega
  exact b0 (blockBase_inj hb h0 (e.trans (blockBase_zero f).symm))

theorem termSeg_ne_blockBase {f : ssa.SsaFunction} {o b : Nat} (ho : o < f.blocks.val.length)
    (hb : b < f.blocks.val.length) (hne : o ≠ b) : termSeg f o ho ≠ blockBase f b := by
  intro e
  have hx : segOffset f.blocks.val[o].instrs.val f.blocks.val[o].instrs.val.length ≤
      segOffset f.blocks.val[o].instrs.val f.blocks.val[o].instrs.val.length := Nat.le_refl _
  exact hne (block_of_node ho hb hx (Nat.zero_le _) (by simpa [termSeg] using e))

/-- **One binding.** Let `v` be parameter `k` of block `b`, whose only incoming segment edge
leaves the terminator `Jump b args` of `o`, and let `w = args[k]`. If `b` is reachable, every
use preceded by `v` is preceded by `w`. -/
theorem binding_precedes {f : ssa.SsaFunction} (h : VerifiedFacts f) (rows : RowsFit f.blocks.val)
    {G : ssa.verify.SegGraph} {defs : ssa.verify.Defs} (run : ssa.verify.build_segments f = ok G)
    (hcol : ssa.verify.collect_defs f G = ok (some defs))
    {b o k : Nat} (hb : b < f.blocks.val.length) (ho : o < f.blocks.val.length) (hne : o ≠ b)
    (b0 : b ≠ 0) (reach : Reachable G (blockBase f b))
    (inB : ∀ src, SegmentEdge G src (blockBase f b) → src = termSeg f o ho)
    {target : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    (jump : f.blocks.val[o].term = .Jump target args)
    {v w : ssa.ValId} (param : f.blocks.val[b].params.val[k]? = some v)
    (arg : args.val[k]? = some w) {node : Std.U32} {pos : Std.I64}
    (hv : Precedes f G defs v node pos) : Precedes f G defs w node pos := by
  obtain ⟨nodeO, posO, termEq, hwpre⟩ := arg_precedes h rows run hcol ho jump arg
  obtain ⟨hwn, hwp, siteW, walksW, _⟩ := hwpre
  obtain ⟨hvn, vNode⟩ := param_node rows run hcol hb param hv
  obtain ⟨_, _, _, walksV, _⟩ := hv
  have bb0 := blockBase_ne_zero hb b0
  have hneT := termSeg_ne_blockBase ho hb hne
  have domB : PathDom G (blockBase f b) node.val := fun path hw => vNode ▸ walksV path hw
  have domW : PathDom G (defs.node.val[w.val]'hwn).val (termSeg f o ho) :=
    fun path hw => walksW path (termEq ▸ hw)
  refine ⟨hwn, hwp, siteW, fun path hw => ?_, fun heq => ?_⟩
  · obtain ⟨r, hs, hr⟩ := walk_suffix hw (domB path hw)
    obtain ⟨rest, rfl, hrest⟩ := walk_pred bb0 inB hr
    exact hs.subset (List.mem_cons_of_mem _ (domW rest hrest))
  · exfalso
    have domNW : PathDom G node.val (termSeg f o ho) := by
      rw [← heq]; exact domW
    exact PathDom.antisymm hneT (PathDom.pred_self bb0 inB) (domB.trans domNW) reach

/-- When the argument `w` is itself a parameter of a block `b'`, `b'` strictly dominates `b`. -/
theorem binding_dom {f : ssa.SsaFunction} (h : VerifiedFacts f) (rows : RowsFit f.blocks.val)
    {G : ssa.verify.SegGraph} {defs : ssa.verify.Defs} (run : ssa.verify.build_segments f = ok G)
    (hcol : ssa.verify.collect_defs f G = ok (some defs))
    {b o k : Nat} (hb : b < f.blocks.val.length) (ho : o < f.blocks.val.length) (hne : o ≠ b)
    (b0 : b ≠ 0) (reach : Reachable G (blockBase f b))
    (inB : ∀ src, SegmentEdge G src (blockBase f b) → src = termSeg f o ho)
    {target : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    (jump : f.blocks.val[o].term = .Jump target args) {w : ssa.ValId} (arg : args.val[k]? = some w)
    {b' k' : Nat} (hb' : b' < f.blocks.val.length) (param' : f.blocks.val[b'].params.val[k']? = some w) :
    PathDom G (blockBase f b') (blockBase f b) ∧ b' ≠ b := by
  obtain ⟨nodeO, posO, termEq, hwpre⟩ := arg_precedes h rows run hcol ho jump arg
  obtain ⟨hwn, wNode⟩ := param_node rows run hcol hb' param' hwpre
  obtain ⟨_, _, _, walksW, _⟩ := hwpre
  have bb0 := blockBase_ne_zero hb b0
  have domW : PathDom G (blockBase f b') (termSeg f o ho) :=
    fun path hw => wNode ▸ walksW path (termEq ▸ hw)
  have dom := domW.trans (PathDom.pred_self bb0 inB)
  refine ⟨dom, fun same => ?_⟩
  subst same
  exact PathDom.antisymm (termSeg_ne_blockBase ho hb hne) (PathDom.pred_self bb0 inB) domW reach

/-! ### The resolved table -/

theorem precedesIdx_lt {f : ssa.SsaFunction} {G : ssa.verify.SegGraph} {defs : ssa.verify.Defs}
    {a : Nat} {node : Std.U32} {pos : Std.I64} (h : PrecedesIdx f G defs a node pos) :
    a < 2 ^ 32 := by
  obtain ⟨_, _, site, _⟩ := h
  obtain ⟨l, dl, _⟩ := site_loc site
  obtain ⟨_, x, _, rfl⟩ := definedAt_block dl
  have := x.hBounds
  simpa using this

/-- The facts about one absorbed block that `merge_blocks` guarantees. -/
def AbsorbedIncoming (f : ssa.SsaFunction) (chains : Nat → List Nat) : Prop :=
  ∀ c, c < f.blocks.val.length → chains c = [] →
    c ≠ 0 ∧ ∃ (p : Nat) (blkP : ssa.SsaBlock) (target : ssa.BlockId) (args : alloc.vec.Vec ssa.ValId),
      f.blocks.val[p]? = some blkP ∧ blkP.term = .Jump target args ∧ target.val = c ∧
      (∀ x blk, f.blocks.val[x]? = some blk → x ≠ p → c ∉ blockTargets blk) ∧ c ∉ exitTargets blkP

/-- A table move, read as a binding: `v` is parameter `k` of the absorbed block `b`, `w` the
argument the `Jump` of `b`'s unique predecessor `o` passes for it. -/
theorem binding_setup {f : ssa.SsaFunction} {G : ssa.verify.SegGraph}
    (run : ssa.verify.build_segments f = ok G) (rows : RowsFit f.blocks.val)
    (armsOk : ∀ blk ∈ f.blocks.val, ∃ arms, opt.ir.term_arms blk.term (alloc.vec.Vec.new _) = ok arms)
    {chains : Nat → List Nat} (incoming : AbsorbedIncoming f chains) {v w : ssa.ValId}
    (binding : AbsorbedBinding f chains v w) :
    ∃ (b o k : Nat) (hb : b < f.blocks.val.length) (ho : o < f.blocks.val.length)
      (target : ssa.BlockId) (args : alloc.vec.Vec ssa.ValId),
      chains b = [] ∧ o ≠ b ∧ b ≠ 0 ∧ f.blocks.val[o].term = .Jump target args ∧
      f.blocks.val[b].params.val[k]? = some v ∧ args.val[k]? = some w ∧
      ∀ src, SegmentEdge G src (blockBase f b) → src = termSeg f o ho := by
  obtain ⟨b, o, k, blkO, blkB, target, args, empty, hb, hne, atO, jump, named, atB, param, arg⟩ :=
    binding
  obtain ⟨b0, p, blkP, targetP, argsP, atP, jumpP, namedP, others, noExit⟩ :=
    incoming b hb empty
  have hop : o = p := by
    by_contra diff
    apply others o blkO atO diff
    refine List.mem_append_right _ ?_
    rw [jump, armTargets_jump, named]; exact List.mem_singleton_self _
  subst hop
  cases Option.some.inj (atO.symm.trans atP)
  obtain ⟨ho, eo⟩ := List.getElem?_eq_some_iff.mp atO
  subst eo
  obtain ⟨_, eb⟩ := List.getElem?_eq_some_iff.mp atB
  subst eb
  exact ⟨b, o, k, hb, ho, target, args, empty, hne, b0, jump, param, arg,
    fun src he => entry_edge_unique run rows armsOk hb ho others noExit he⟩

/-- **Resolved dominance.** Every entry of the resolved `merge_blocks` table moves a use to a
value whose definition precedes it. -/
theorem resolved_precedes {f : ssa.SsaFunction} (h : VerifiedFacts f) (rows : RowsFit f.blocks.val)
    (reach : AllReachable f)
    (armsOk : ∀ blk ∈ f.blocks.val, ∃ arms, opt.ir.term_arms blk.term (alloc.vec.Vec.new _) = ok arms)
    {chains : Nat → List Nat} {table : alloc.vec.Vec ssa.ValId}
    (bind : TableBindings f chains table) (incoming : AbsorbedIncoming f chains)
    {resolved : Slice ssa.ValId} (resolve : opt.rewrite.resolve_subst table.slice = ok resolved)
    {G : ssa.verify.SegGraph} {defs : ssa.verify.Defs} (run : ssa.verify.build_segments f = ok G)
    (hcol : ssa.verify.collect_defs f G = ok (some defs)) :
    ∀ (v w : ssa.ValId) (node : Std.U32) (pos : Std.I64), resolved.val[v.val]? = some w →
      Precedes f G defs v node pos → Precedes f G defs w node pos := by
  let R : Nat → Nat → Prop := fun a c => ∀ node pos,
    PrecedesIdx f G defs a node pos → PrecedesIdx f G defs c node pos
  have input : ∀ row (rep : ssa.ValId), table.slice.val[row]? = some rep → R row rep.val := by
    intro row rep hrow node pos hpa
    have hlt := precedesIdx_lt hpa
    let vR : ssa.ValId := UScalar.ofNatCore row (by simpa using hlt)
    have hvR : vR.val = row := UScalar.ofNatCore_val_eq _
    have hrow' : table.val[vR.val]? = some rep := by rw [hvR]; exact hrow
    by_cases same : rep = vR
    · subst same; rw [hvR]; exact hpa
    obtain ⟨b, o, k, hb, ho, target, args, _, hne, b0, jump, param, arg, inB⟩ :=
      binding_setup run rows armsOk incoming (bind.moved vR rep hrow' same)
    have hv : Precedes f G defs vR node pos := by rw [precedes_eq_at, hvR]; exact hpa
    exact binding_precedes h rows run hcol hb ho hne b0 (reach.reach run b hb) inB jump param arg hv
  have resolvedR := FullPassSound.Gvn.production_resolve_subst_relation R
    (fun _ _ _ h => h) (fun hab hbc node pos h => hbc node pos (hab node pos h)) input resolve
  intro v w node pos hw hv
  exact resolvedR v.val w hw node pos hv

/-- Every entry of the resolved table keeps the value's type. -/
theorem resolved_types {f : ssa.SsaFunction} (struct : StructOK f)
    {chains : Nat → List Nat} {table : alloc.vec.Vec ssa.ValId}
    (bind : TableBindings f chains table)
    {resolved : Slice ssa.ValId} (resolve : opt.rewrite.resolve_subst table.slice = ok resolved) :
    ∀ (v w : ssa.ValId), resolved.val[v.val]? = some w → f.val_types.val[w.val]? = f.val_types.val[v.val]? := by
  let T : Nat → Nat → Prop := fun a c => a < 2 ^ 32 →
    c < 2 ^ 32 ∧ f.val_types.val[c]? = f.val_types.val[a]?
  have input : ∀ row (rep : ssa.ValId), table.slice.val[row]? = some rep → T row rep.val := by
    intro row rep hrow hlt
    refine ⟨by have := rep.hBounds; simpa using this, ?_⟩
    let vR : ssa.ValId := UScalar.ofNatCore row (by simpa using hlt)
    have hvR : vR.val = row := UScalar.ofNatCore_val_eq _
    have hrow' : table.val[vR.val]? = some rep := by rw [hvR]; exact hrow
    by_cases same : rep = vR
    · subst same; rw [hvR]
    obtain ⟨b, o, k, blkO, blkB, target, args, _, hb, _, atO, jump, named, atB, param, arg⟩ :=
      bind.moved vR rep hrow' same
    obtain ⟨ho, eo⟩ := List.getElem?_eq_some_iff.mp atO
    subst eo
    have term := (struct.2 o ho).1
    rw [jump] at term
    obtain ⟨ht, hlen, hk⟩ := term
    obtain ⟨hkA, eA⟩ := List.getElem?_eq_some_iff.mp arg
    obtain ⟨hkP, eP⟩ := List.getElem?_eq_some_iff.mp param
    have hbt : f.blocks.val[target.val] = blkB := by
      have atT : f.blocks.val[target.val]? = some blkB := by rw [named]; exact atB
      exact (List.getElem?_eq_some_iff.mp atT).2
    have hkP' : k < f.blocks.val[target.val].params.val.length := by rw [hbt]; exact hkP
    obtain ⟨ha, hp, he⟩ := hk k hkA hkP'
    have ep : f.blocks.val[target.val].params.val[k] = vR := by
      exact (List.getElem_of_eq (congrArg (fun blk : ssa.SsaBlock => blk.params.val) hbt) hkP').trans eP
    rw [← hvR, ← eA, ← ep, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hp, he]
  have resolvedT := FullPassSound.Gvn.production_resolve_subst_relation T
    (fun _ h => ⟨h, rfl⟩)
    (fun hab hbc ha => ⟨(hbc (hab ha).1).1, (hbc (hab ha).1).2.trans (hab ha).2⟩) input resolve
  intro v w hw
  have := v.hBounds
  exact (resolvedT v.val w hw (by simpa using this)).2

/-! ### Resolved values are never absorbed parameters -/

/-- `w` is a parameter of an absorbed block. -/
def AbsorbedValue (f : ssa.SsaFunction) (chains : Nat → List Nat) (w : ssa.ValId) : Prop :=
  ∃ (b k : Nat) (hb : b < f.blocks.val.length), chains b = [] ∧
    f.blocks.val[b].params.val[k]? = some w

open Classical in
/-- The length of a shortest entry walk to `n` (`0` when there is none). -/
noncomputable def walkDist (G : ssa.verify.SegGraph) (n : Nat) : Nat :=
  if h : ∃ k path, SegmentWalk G n path ∧ path.length = k then Nat.find h else 0

theorem walkDist_le {G : ssa.verify.SegGraph} {n : Nat} {path : List Nat}
    (hw : SegmentWalk G n path) : walkDist G n ≤ path.length := by
  classical
  have h : ∃ k path, SegmentWalk G n path ∧ path.length = k := ⟨_, path, hw, rfl⟩
  unfold walkDist
  rw [dif_pos h]
  exact Nat.find_min' h ⟨path, hw, rfl⟩

theorem walkDist_spec {G : ssa.verify.SegGraph} {n : Nat} (hr : Reachable G n) :
    ∃ path, SegmentWalk G n path ∧ path.length = walkDist G n := by
  classical
  obtain ⟨p, hp⟩ := hr
  have h : ∃ k path, SegmentWalk G n path ∧ path.length = k := ⟨_, p, hp, rfl⟩
  unfold walkDist
  rw [dif_pos h]
  exact Nat.find_spec h

theorem walkDist_pos {G : ssa.verify.SegGraph} {n : Nat} (hr : Reachable G n) : 0 < walkDist G n := by
  obtain ⟨p, hp, hl⟩ := walkDist_spec hr
  have := walk_head hp
  cases p with
  | nil => simp at this
  | cons _ _ => simp at hl; omega

/-- A strict dominator of a reachable segment is strictly closer to the entry. -/
theorem walkDist_lt {G : ssa.verify.SegGraph} {a n : Nat} (dom : PathDom G a n) (hne : a ≠ n)
    (hr : Reachable G n) : walkDist G a < walkDist G n := by
  obtain ⟨p, hp, hl⟩ := walkDist_spec hr
  obtain ⟨r, hs, hr'⟩ := walk_suffix hp (dom p hp)
  have := walk_suffix_lt hp hr' hs hne
  have := walkDist_le hr'
  omega

open Classical in
/-- The rank of an absorbed parameter: the entry distance of its block. -/
noncomputable def absorbedRank (f : ssa.SsaFunction) (chains : Nat → List Nat)
    (G : ssa.verify.SegGraph) (w : ssa.ValId) : Nat :=
  if h : AbsorbedValue f chains w then walkDist G (blockBase f (Classical.choose h)) else 0

theorem absorbedRank_eq {f : ssa.SsaFunction} {chains : Nat → List Nat} {G : ssa.verify.SegGraph}
    (distinct : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup) {w : ssa.ValId} {b k : Nat}
    (hb : b < f.blocks.val.length) (empty : chains b = [])
    (param : f.blocks.val[b].params.val[k]? = some w) :
    absorbedRank f chains G w = walkDist G (blockBase f b) := by
  have h : AbsorbedValue f chains w := ⟨b, k, hb, empty, param⟩
  unfold absorbedRank
  rw [dif_pos h]
  obtain ⟨k', hb', _, param'⟩ := Classical.choose_spec h
  have d1 : DefinedAt f w.val (.param (Classical.choose h)) :=
    ⟨hb', w, List.mem_of_getElem? param', rfl⟩
  have d2 : DefinedAt f w.val (.param b) := ⟨hb, w, List.mem_of_getElem? param, rfl⟩
  cases definedAt_unique distinct d1 d2
  rfl

/-- **Resolved values are kept.** With every block reachable, the resolved `merge_blocks` table
sends every in-range value to a value that is not a parameter of an absorbed block. -/
theorem resolved_kept {f : ssa.SsaFunction} (h : VerifiedFacts f) (rows : RowsFit f.blocks.val)
    (reach : AllReachable f)
    (armsOk : ∀ blk ∈ f.blocks.val, ∃ arms, opt.ir.term_arms blk.term (alloc.vec.Vec.new _) = ok arms)
    {chains : Nat → List Nat} {table : alloc.vec.Vec ssa.ValId}
    (bind : TableBindings f chains table) (incoming : AbsorbedIncoming f chains)
    {resolved : Slice ssa.ValId} (resolve : opt.rewrite.resolve_subst table.slice = ok resolved) :
    ∀ v : ssa.ValId, v.val < table.val.length →
      ∃ u, resolved.val[v.val]? = some u ∧ ¬ AbsorbedValue f chains u := by
  obtain ⟨G, defs, run, hcol, _, _⟩ := h.dom
  have fits : FullPassSound.Gvn.instructionCount f.blocks.val < 2 ^ 32 := so_instr_sum_lt rows
  obtain ⟨distinct, inRange⟩ := FullPassSound.Gvn.collect_defs_layout
    (FullPassSound.Gvn.verifier_definition_nodes_fit run fits) hcol
  have sliceVal : table.slice.val = table.val := rfl
  have avoid := Extracted.RewriteSubst.resolve_avoids (Good := fun _ => True)
    (Moved := AbsorbedValue f chains) (rank := absorbedRank f chains G) ?fix ?step ?zero ?range resolve
  · intro v hv
    obtain ⟨u, hu, _, hk⟩ := avoid.2 v trivial (by rw [sliceVal]; exact hv)
    exact ⟨u, hu, hk⟩
  case fix =>
    intro v w hw stay
    by_contra moved
    obtain ⟨b, o, k, blkO, blkB, target, args, empty, hb, _, _, _, _, atB, param, _⟩ :=
      bind.moved v w (by rw [← sliceVal]; exact hw) moved
    obtain ⟨_, eb⟩ := List.getElem?_eq_some_iff.mp atB
    subst eb
    exact stay ⟨b, k, hb, empty, param⟩
  case step =>
    rintro p - ⟨b, k, hb, empty, param⟩
    obtain ⟨w, hw, binding⟩ := bind.bound b k _ p empty hb (List.getElem?_eq_getElem hb) param
    refine ⟨w, by rw [sliceVal]; exact hw, trivial, ?_⟩
    obtain ⟨b2, o, k2, hb2, ho, target, args, empty2, hne, b0, jump, param2, arg, inB⟩ :=
      binding_setup run rows armsOk incoming binding
    have d1 : DefinedAt f p.val (.param b2) := ⟨hb2, p, List.mem_of_getElem? param2, rfl⟩
    have d2 : DefinedAt f p.val (.param b) := ⟨hb, p, List.mem_of_getElem? param, rfl⟩
    have hbb : b2 = b := by
      have e := definedAt_unique distinct d1 d2
      injection e
    subst hbb
    have hreach := reach.reach run b2 hb2
    rw [absorbedRank_eq distinct hb2 empty2 param2]
    by_cases hw' : AbsorbedValue f chains w
    · obtain ⟨b', k', hb', empty', param'⟩ := hw'
      rw [absorbedRank_eq distinct hb' empty' param']
      obtain ⟨dom, hne'⟩ := binding_dom h rows run hcol hb2 ho hne b0 hreach inB jump arg hb' param'
      exact walkDist_lt dom (fun e => hne' (blockBase_inj hb' hb2 e)) hreach
    · unfold absorbedRank
      rw [dif_neg hw']
      exact walkDist_pos hreach
  case zero =>
    intro v hv
    unfold absorbedRank
    rw [dif_neg hv]
  case range =>
    rintro p ⟨b, k, hb, _, param⟩
    rw [sliceVal, bind.length]
    have d : DefinedAt f p.val (.param b) := ⟨hb, p, List.mem_of_getElem? param, rfl⟩
    obtain ⟨hb', x, hx, e⟩ := definedAt_block d
    have : x = p := valId_ext e
    subst this
    exact inRange x (List.mem_flatMap.mpr ⟨_, List.getElem_mem hb', hx⟩)

end BeamcProofs.Opt.Preserve
