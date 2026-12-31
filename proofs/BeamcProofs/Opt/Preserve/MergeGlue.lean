import BeamcProofs.Opt.Preserve.MergeShape
import BeamcProofs.Opt.Preserve.SubstFacts
import BeamcProofs.Opt.Extracted.MergeBlocksSubstituted
import BeamcProofs.Opt.Extracted.SroaSubstTable
/-
  Glue between the source `f`, the substituted source `fs` and the output `g` of a splicing
  `merge_blocks` run: block ids, the function header, terminator arms, the single entry of
  absorbed rows, and reachability all carry over from `f` to `fs` (a substitution in place)
  and from `fs` to `g` (the splice).
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.MergeBlocksPreds (sideExit exitTargets armTargets blockTargets
  pred_counts_arms)
open BeamcProofs.Opt.Extracted.MergeBlocksEntry (Spliced absorbed)
open BeamcProofs.Opt.FullPassSound.Gvn (RewrittenBlocks RewrittenBlock replacementId
  production_substitution_frame production_apply_substitution)

/-! ### Ids -/

/-- Every row of the merge plan keeps its source block's id. -/
theorem plan_rows_ids {f output : ssa.SsaFunction} {count : U32}
    (plan : MergeBlocks.Output f output count) :
    ∀ r : Nat, plan.rows.val[r]?.map (fun b : ssa.SsaBlock => b.id) = f.blocks.val[r]?.map (fun b : ssa.SsaBlock => b.id) := by
  suffices held : ∀ {rows : alloc.vec.Vec ssa.SsaBlock} {merged : U32} {table : alloc.vec.Vec ssa.ValId},
      MergeBlocks.History plan.preds (f.blocks, 0#u32, plan.initial) (rows, merged, table) →
      ∀ r : Nat, rows.val[r]?.map (fun b : ssa.SsaBlock => b.id) = f.blocks.val[r]?.map (fun b : ssa.SsaBlock => b.id) from held plan.history
  intro rows merged table history
  generalize hStart : ((f.blocks, 0#u32, plan.initial) :
    alloc.vec.Vec ssa.SsaBlock × U32 × alloc.vec.Vec ssa.ValId) = start at history
  generalize hFinish : ((rows, merged, table) :
    alloc.vec.Vec ssa.SsaBlock × U32 × alloc.vec.Vec ssa.ValId) = finish at history
  induction history generalizing rows merged table with
  | refl =>
    subst hStart
    cases hFinish
    intro r; rfl
  | @join before after _ _ oldTable newTable a past edit nonEntry oneIncoming _ ih =>
    cases hFinish
    have ih' := ih rfl
    intro r
    by_cases ha : a.val = r
    · subst ha
      rw [edit.afterPred, ← ih' a.val, edit.beforePred]
      simp [edit.id]
    · by_cases hb : edit.b.val = r
      · subst hb
        rw [edit.afterSucc, ← ih', edit.beforeSucc]
        rfl
      · rw [edit.other r ha hb]
        exact ih' r

/-- The output of a splicing run keeps the substituted source's block ids. -/
theorem glue_ids {f fs g output : ssa.SsaFunction} {count : U32}
    (plan : MergeBlocks.Output f output count) {resolved : Slice ssa.ValId}
    (runG : opt.rewrite.apply_subst { f with blocks := plan.rows } plan.table.slice = ok (g, resolved))
    (rewrittenS : RewrittenBlocks resolved f.blocks fs.blocks) :
    ∀ r (hr : r < g.blocks.val.length) (hr' : r < fs.blocks.val.length),
      g.blocks.val[r].id = fs.blocks.val[r].id := by
  obtain ⟨_, _, rwG⟩ := production_substitution_frame runG
  intro r hr hr'
  have hrows : r < plan.rows.val.length := by
    have := rwG.1; simp only at this; omega
  have hf : r < f.blocks.val.length := by have := rewrittenS.1; omega
  obtain ⟨out, hout, rbG⟩ := rwG.2 r _ (List.getElem?_eq_getElem hrows)
  rw [List.getElem?_eq_getElem hr] at hout
  cases Option.some.inj hout
  obtain ⟨out', hout', rbS⟩ := rewrittenS.2 r _ (List.getElem?_eq_getElem hf)
  rw [List.getElem?_eq_getElem hr'] at hout'
  cases Option.some.inj hout'
  have hid := plan_rows_ids plan r
  rw [List.getElem?_eq_getElem hrows, List.getElem?_eq_getElem hf] at hid
  simp only [Option.map_some, Option.some.injEq] at hid
  rw [rbG.id, rbS.id]
  exact hid

/-! ### The header -/

theorem glue_header {f fs g : ssa.SsaFunction} {rows : alloc.vec.Vec ssa.SsaBlock}
    {table resolved resolved' : Slice ssa.ValId}
    (runG : opt.rewrite.apply_subst { f with blocks := rows } table = ok (g, resolved))
    (runS : opt.rewrite.apply_subst f table = ok (fs, resolved')) :
    g = { fs with blocks := g.blocks } ∧ { fs with blocks := f.blocks } = f := by
  obtain ⟨_, frameG, _⟩ := production_substitution_frame runG
  obtain ⟨_, frameS, _⟩ := production_substitution_frame runS
  refine ⟨?_, frameS⟩
  rcases g with ⟨_, _, _, _, _, _, _, _, _⟩
  rcases fs with ⟨_, _, _, _, _, _, _, _, _⟩
  rcases f with ⟨_, _, _, _, _, _, _, _, _⟩
  simp only [ssa.SsaFunction.mk.injEq] at frameG frameS ⊢
  simp_all

/-! ### Terminator arms -/

theorem glue_arms_fs {f fs : ssa.SsaFunction} {aliases : Slice ssa.ValId}
    (rewritten : RewrittenBlocks aliases f.blocks fs.blocks)
    (armsF : ∀ blk ∈ f.blocks.val, ∃ arms, opt.ir.term_arms blk.term (alloc.vec.Vec.new _) = ok arms) :
    ∀ blk ∈ fs.blocks.val, ∃ arms, opt.ir.term_arms blk.term (alloc.vec.Vec.new _) = ok arms := by
  intro blk hblk
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hblk
  have hcf : c < f.blocks.val.length := by have := rewritten.1; omega
  obtain ⟨out, hout, rb⟩ := rewritten.2 c _ (List.getElem?_eq_getElem hcf)
  rw [List.getElem?_eq_getElem hc] at hout
  cases Option.some.inj hout
  obtain ⟨arms, run⟩ := armsF _ (List.getElem_mem hcf)
  exact ⟨arms, (Sroa.term_subst_arms rb.term _).trans run⟩

/-! ### Absorbed rows -/

theorem glue_incoming_f {f : ssa.SsaFunction} {preds : alloc.vec.Vec U32}
    {rows : alloc.vec.Vec ssa.SsaBlock} {chains : Nat → List Nat}
    (held : Spliced f preds rows chains) (counted : opt.rewrite.pred_counts f = ok preds) :
    AbsorbedIncoming f chains :=
  fun _ hc empty => held.absorbed_incoming counted hc (by simp [absorbed, empty])

theorem sideExit_subst (ρ : ssa.ValId → ssa.ValId) (ins : ssa.SsaInstr) :
    sideExit (substInstr ρ ins) = sideExit ins := by
  rw [← edgeOf_eq_sideExit, ← edgeOf_eq_sideExit, edgeOf_subst]

theorem exitTargets_subst (ρ : ssa.ValId → ssa.ValId) (blk : ssa.SsaBlock) :
    exitTargets (substBlock ρ blk) = exitTargets blk := by
  unfold exitTargets
  rw [substBlock_instrs_val, List.filterMap_map]
  congr 1
  funext ins
  simp only [Function.comp_def, sideExit_subst]

theorem glue_incoming_fs {f fs : ssa.SsaFunction} {aliases : Slice ssa.ValId}
    {chains : Nat → List Nat} (frame : { fs with blocks := f.blocks } = f)
    (rewritten : RewrittenBlocks aliases f.blocks fs.blocks) (incoming : AbsorbedIncoming f chains) :
    AbsorbedIncoming fs chains := by
  have hfs := subst_fn_eq frame rewritten
  have hlen := rewritten.1
  have atFs : ∀ x : Nat, fs.blocks.val[x]? = (f.blocks.val[x]?).map (substBlock (replacementId aliases)) := by
    intro x; rw [hfs, substFn_blocks_val, List.getElem?_map]
  have targets : ∀ (x : Nat) (orig : ssa.SsaBlock), f.blocks.val[x]? = some orig →
      blockTargets (substBlock (replacementId aliases) orig) = blockTargets orig := by
    intro x orig horig
    obtain ⟨out, hout, rb⟩ := rewritten.2 x orig horig
    rw [atFs, horig, Option.map_some] at hout
    cases Option.some.inj hout
    unfold blockTargets
    rw [exitTargets_subst, Sroa.armTargets_subst rb.term]
  intro c hc empty
  have hcf : c < f.blocks.val.length := by omega
  obtain ⟨hne, p, blkP, target, args, atP, jump, named, others, noExit⟩ := incoming c hcf empty
  refine ⟨hne, p, substBlock (replacementId aliases) blkP, target, vmap (replacementId aliases) args,
    by rw [atFs, atP]; rfl, by simp [jump, substTerm], named, fun x blk hx hxp => ?_, ?_⟩
  · rw [atFs] at hx
    cases hox : f.blocks.val[x]? with
    | none => rw [hox] at hx; cases hx
    | some orig =>
      rw [hox, Option.map_some] at hx
      cases Option.some.inj hx
      rw [targets x orig hox]
      exact others x orig hox hxp
  · rw [exitTargets_subst]; exact noExit

/-! ### Reachability -/

theorem blockBase_subst (ρ : ssa.ValId → ssa.ValId) (f : ssa.SsaFunction) (b : Nat) :
    blockBase (substFn ρ f) b = blockBase f b := by
  have hm : (substFn ρ f).blocks.val.map blockSegCount = f.blocks.val.map blockSegCount := by
    rw [substFn_blocks_val, List.map_map]
    congr 1
    funext blk
    simp [blockSegCount, segOffset_subst]
  unfold blockBase
  rw [List.map_take, List.map_take, hm]

theorem glue_reachable_fs {f fs : ssa.SsaFunction} {aliases : Slice ssa.ValId}
    (rows : RowsFit f.blocks.val) (frame : { fs with blocks := f.blocks } = f)
    (rewritten : RewrittenBlocks aliases f.blocks fs.blocks) (reach : AllReachable f) :
    AllReachable fs := by
  obtain rfl := subst_fn_eq frame rewritten
  obtain ⟨G, runF, hreach⟩ := reach
  have rowsG := rows_subst (ρ := replacementId aliases) rows
  obtain ⟨G', runG, _, hss, hsl, _, _⟩ := build_segments_skeleton runF (by simp)
    (fun i hv hw => by simp) rows rowsG (build_segments_small runF)
  refine ⟨G', runG, fun b hb => ?_⟩
  have hbf : b < f.blocks.val.length := by simpa using hb
  obtain ⟨path, hw⟩ := hreach b hbf
  rw [blockBase_subst]
  refine ⟨path, segmentWalk_of_edges (fun a c he => ?_) hw⟩
  rw [segmentEdge_congr hss hsl]
  exact he

/-! ### Uses of the substituted source avoid absorbed parameters -/

theorem absorbedValue_subst {ρ : ssa.ValId → ssa.ValId} {f : ssa.SsaFunction} {chains : Nat → List Nat}
    {v : ssa.ValId} (h : AbsorbedValue (substFn ρ f) chains v) : AbsorbedValue f chains v := by
  obtain ⟨b, k, hb, he, hp⟩ := h
  have hb' : b < f.blocks.val.length := by simpa using hb
  exact ⟨b, k, hb', he, by simpa using hp⟩

/-- Every use the verifier enumerates in the substituted source names a kept value, when every
resolved representative is kept. -/
theorem glue_kept {f fs : ssa.SsaFunction} {resolved : Slice ssa.ValId} {chains : Nat → List Nat}
    {table : alloc.vec.Vec ssa.ValId} (h : VerifiedFacts f)
    (frame : { fs with blocks := f.blocks } = f)
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks)
    (tableLen : table.val.length = f.val_types.val.length)
    (kept : ∀ v : ssa.ValId, v.val < table.val.length →
      ∃ u, resolved.val[v.val]? = some u ∧ ¬ AbsorbedValue f chains u) :
    (∀ b (hb : b < fs.blocks.val.length) i (hi : i < fs.blocks.val[b].instrs.val.length) uses,
      ssa.verify.instr_uses fs.blocks.val[b].instrs.val[i] (alloc.vec.Vec.new _) = ok uses →
      ∀ v ∈ uses.val, ¬ AbsorbedValue fs chains v) ∧
    (∀ b (hb : b < fs.blocks.val.length) uses,
      ssa.verify.term_uses fs.blocks.val[b].term (alloc.vec.Vec.new _) = ok uses →
      ∀ v ∈ uses.val, ¬ AbsorbedValue fs chains v) := by
  obtain rfl := subst_fn_eq frame rewritten
  have image : ∀ u : ssa.ValId, u.val < f.val_types.val.length →
      ¬ AbsorbedValue (substFn (replacementId resolved) f) chains (replacementId resolved u) := by
    intro u hu ha
    obtain ⟨w, hw, hk⟩ := kept u (by rw [tableLen]; exact hu)
    have : replacementId resolved u = w := by simp [replacementId, hw]
    rw [this] at ha
    exact hk (absorbedValue_subst ha)
  refine ⟨fun b hb i hi uses hu v hv => ?_, fun b hb uses hu v hv => ?_⟩
  · have hbf : b < f.blocks.val.length := by simpa using hb
    have hif : i < f.blocks.val[b].instrs.val.length := by simpa using hi
    obtain ⟨usesF, huF, hlt⟩ := facts_instr_uses h hbf hif
    obtain ⟨uses', hu', hval⟩ := instr_uses_subst (replacementId resolved) huF
    have e : (substFn (replacementId resolved) f).blocks.val[b].instrs.val[i] =
        substInstr (replacementId resolved) f.blocks.val[b].instrs.val[i] := by simp
    rw [e, hu'] at hu
    cases Result.ok_injective hu
    rw [hval] at hv
    obtain ⟨u, hum, rfl⟩ := List.mem_map.mp hv
    exact image u (hlt u hum)
  · have hbf : b < f.blocks.val.length := by simpa using hb
    obtain ⟨usesF, huF, hlt⟩ := facts_term_uses h hbf
    obtain ⟨uses', hu', hval⟩ := term_uses_subst (replacementId resolved) huF
    have e : (substFn (replacementId resolved) f).blocks.val[b].term =
        substTerm (replacementId resolved) f.blocks.val[b].term := by simp
    rw [e, hu'] at hu
    cases Result.ok_injective hu
    rw [hval] at hv
    obtain ⟨u, hum, rfl⟩ := List.mem_map.mp hv
    exact image u (hlt u hum)

/-! ### Everything a splicing run gives -/

/-- **Merge glue.** A splicing `merge_blocks` run, for one choice of chains that both describes
the plan rows and binds the plan table, factors through the substituted source `fs`, which keeps
`f`'s header, arms, single-entry absorbed rows and reachability, and whose uses name only kept
values; the output keeps `fs`'s ids and header. -/
theorem merge_glue {f output : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.merge_blocks f = ok (count, output)) (merged : 0#u32 < count)
    (h : VerifiedFacts f) (rows : RowsFit f.blocks.val) (reach : AllReachable f) :
    ∃ (plan : MergeBlocks.Output f output count) (chains : Nat → List Nat) (fs : ssa.SsaFunction)
      (resolved : Slice ssa.ValId),
      opt.rewrite.apply_subst { f with blocks := plan.rows } plan.table.slice = ok (output, resolved) ∧
      opt.rewrite.apply_subst f plan.table.slice = ok (fs, resolved) ∧
      opt.rewrite.resolve_subst plan.table.slice = ok resolved ∧
      Spliced f plan.preds plan.rows chains ∧
      MergeBlocksEntry.TableBindings f chains plan.table ∧
      RewrittenBlocks resolved f.blocks fs.blocks ∧
      Spliced fs plan.preds output.blocks chains ∧
      output = { fs with blocks := output.blocks } ∧ { fs with blocks := f.blocks } = f ∧
      (∀ r (hr : r < output.blocks.val.length) (hr' : r < fs.blocks.val.length),
        output.blocks.val[r].id = fs.blocks.val[r].id) ∧
      (∀ blk ∈ f.blocks.val, ∃ arms, opt.ir.term_arms blk.term (alloc.vec.Vec.new _) = ok arms) ∧
      (∀ blk ∈ fs.blocks.val, ∃ arms, opt.ir.term_arms blk.term (alloc.vec.Vec.new _) = ok arms) ∧
      AbsorbedIncoming f chains ∧ AbsorbedIncoming fs chains ∧ AllReachable fs ∧
      (∀ b (hb : b < fs.blocks.val.length) i (hi : i < fs.blocks.val[b].instrs.val.length) uses,
        ssa.verify.instr_uses fs.blocks.val[b].instrs.val[i] (alloc.vec.Vec.new _) = ok uses →
        ∀ v ∈ uses.val, ¬ AbsorbedValue fs chains v) ∧
      (∀ b (hb : b < fs.blocks.val.length) uses,
        ssa.verify.term_uses fs.blocks.val[b].term (alloc.vec.Vec.new _) = ok uses →
        ∀ v ∈ uses.val, ¬ AbsorbedValue fs chains v) := by
  obtain ⟨plan⟩ := MergeBlocks.production_output run
  obtain ⟨G, defs, runF, hcol, _, _⟩ := h.dom
  have fits : FullPassSound.Gvn.instructionCount f.blocks.val < 2 ^ 32 := so_instr_sum_lt rows
  obtain ⟨unique, _⟩ := FullPassSound.Gvn.collect_defs_layout
    (FullPassSound.Gvn.verifier_definition_nodes_fit runF fits) hcol
  obtain ⟨chains, heldF, bind⟩ := MergeBlocksEntry.MergeBlocks.Output.spliced_bindings_of plan
    h.struct (fun blk hblk => (value_bounds_of_facts h blk hblk).1) unique
  obtain ⟨fs, resolved, runG, runS, rewritten, heldS⟩ :=
    MergeBlocksEntry.merge_substituted_source_of plan merged heldF
  have resolve := (production_apply_substitution runS).1
  obtain ⟨header, frame⟩ := glue_header runG runS
  have armsF := pred_counts_arms plan.predCounts
  have incF := glue_incoming_f heldF plan.predCounts
  have kept := resolved_kept h rows reach armsF bind incF resolve
  obtain ⟨keptI, keptT⟩ := glue_kept h frame rewritten bind.length kept
  exact ⟨plan, chains, fs, resolved, runG, runS, resolve, heldF, bind, rewritten, heldS, header, frame,
    glue_ids plan runG rewritten, armsF, glue_arms_fs rewritten armsF, incF,
    glue_incoming_fs frame rewritten incF, glue_reachable_fs rows frame rewritten reach,
    keptI, keptT⟩

end BeamcProofs.Opt.Preserve
