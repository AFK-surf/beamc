import BeamcProofs.Opt.Preserve.GvnDom
import BeamcProofs.Opt.Preserve.DeleteFacts
import BeamcProofs.Opt.Preserve.GvnEdges
/-
  GVN preserves `VerifiedFacts`.

  The final function of a production GVN run is `apply_subst` (by the resolved table) of the
  scanned blocks compacted by the marks. Since every scanned operand is the original one
  rewritten by an earlier version of the final table, and the final table is idempotent, this
  is the compaction by the marks of `substFn ρ f`, `ρ` the resolved table (`gvn_shape`).
  `substFn ρ f` keeps the facts (`substFn_preserves`, with `evidence_precedes` for the
  dominance of every representative), and the compaction is a deletion of keyed, hence
  charge-free, instructions in rows listed by `cfg::rpo`, whose destinations no longer occur
  (`delete_preserves`).
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Gvn (GvnExecution DefinesAt DeletedValue Marked retainedAt
  replacementId verifierDestinations verifierBlockDefinitions verifierInstructionUses_eq
  SegmentEdgesFit CompactedBlock scanShape)
open BeamcProofs.Opt.FullPassSound.Compaction (compact)

/-! ### Pure lemmas -/

theorem compact_map {α β : Type} (g : α → β) :
    ∀ (p : Nat → Bool) (l : List α), compact p (l.map g) = (compact p l).map g
  | _, [] => rfl
  | p, x :: l => by
    simp only [List.map_cons, compact, compact_map g (fun i => p (i + 1)) l]
    split <;> simp

theorem vmap_comp (ρ σ : ssa.ValId → ssa.ValId) (v : alloc.vec.Vec ssa.ValId) :
    vmap ρ (vmap σ v) = vmap (ρ ∘ σ) v := by
  apply alloc.vec.Vec.ext; simp

theorem substInstr_comp (ρ σ : ssa.ValId → ssa.ValId) (ins : ssa.SsaInstr) :
    substInstr ρ (substInstr σ ins) = substInstr (ρ ∘ σ) ins := by
  cases ins with
  | RecvWait t o => cases t <;> simp [substInstr]
  | _ => simp [substInstr, vmap_comp]

theorem gvn_blockBase_subst (ρ : ssa.ValId → ssa.ValId) (f : ssa.SsaFunction) (b : Nat) :
    blockBase (substFn ρ f) b = blockBase f b := by
  have hm : (substFn ρ f).blocks.val.map blockSegCount = f.blocks.val.map blockSegCount := by
    rw [substFn_blocks_val, List.map_map]
    congr 1
    funext blk
    simp [blockSegCount, segOffset_subst]
  unfold blockBase
  rw [List.map_take, List.map_take, hm]

theorem compacted_block {bm : Option (alloc.vec.Vec Bool)} {s : ssa.SsaBlock}
    {t : Option ssa.SsaBlock} (h : CompactedBlock bm (some s) t) :
    ∃ out, t = some out ∧ out.id = s.id ∧ out.params = s.params ∧ out.term = s.term ∧
      out.instrs.val = compact (retainedAt bm) s.instrs.val := by
  have shape : ∃ out, t = some out ∧ out.id = s.id ∧ out.params = s.params ∧ out.term = s.term := by
    cases bm with
    | none => exact ⟨s, h, rfl, rfl, rfl⟩
    | some marks =>
      by_cases empty : marks.val = []
      · simp only [CompactedBlock, empty, ite_true] at h
        exact ⟨s, h, rfl, rfl, rfl⟩
      · simp only [CompactedBlock, ite_eq_right empty] at h
        obtain ⟨source, instructions, same, _, after, _⟩ := h
        cases Option.some.inj same
        exact ⟨_, after, rfl, rfl, rfl⟩
  obtain ⟨out, rfl, hid, hp, ht⟩ := shape
  exact ⟨out, rfl, hid, hp, ht, h.instructions⟩

theorem compacted_none {bm : Option (alloc.vec.Vec Bool)} {t : Option ssa.SsaBlock}
    (h : CompactedBlock bm none t) : t = none := by
  cases bm with
  | none => exact h
  | some marks =>
    by_cases empty : marks.val = []
    · simp only [CompactedBlock, empty, ite_true] at h; exact h
    · simp only [CompactedBlock, ite_eq_right empty] at h
      obtain ⟨_, _, same, _⟩ := h
      cases same

theorem length_eq_of_none {α β : Type} {l : List α} {m : List β}
    (h : ∀ i : Nat, l[i]? = none ↔ m[i]? = none) : l.length = m.length := by
  have h1 := (h l.length).mp (List.getElem?_eq_none_iff.mpr (le_refl _))
  have h2 := (h m.length).mpr (List.getElem?_eq_none_iff.mpr (le_refl _))
  rw [List.getElem?_eq_none_iff] at h1 h2
  omega

/-! ### The final table -/

section Run

variable {input optimized : ssa.SsaProgram} {fi : Std.Usize} {removed : Std.U32}

/-- **GVN preserves `VerifiedFacts`.** The bound on the optimizer's own segment edge buffer,
which its dominance test needs to be read as path dominance, follows from the facts and the row
budget (`segment_edges_fit`). -/
theorem gvn_preserves (run : GvnExecution input optimized fi removed)
    (h : VerifiedFacts run.original) (rows : RowsFit run.original.blocks.val) :
    VerifiedFacts run.updated ∧ RowsFit run.updated.blocks.val := by
  have fits : SegmentEdgesFit run.original run.segments := segment_edges_fit h rows run.segments
  have hn := h.blocks
  have hi : ∀ blk ∈ run.original.blocks.val, blk.instrs.val.length < 2 ^ 32 := by
    intro blk hblk
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hblk
    exact rows_instr_lt rows hb
  have fitsI : FullPassSound.Gvn.instructionCount run.original.blocks.val < 2 ^ 32 :=
    so_instr_sum_lt rows
  have unique := FullPassSound.Gvn.verified_unique_destinations h fitsI
  obtain ⟨entries, inv⟩ := scan_inv (segments := run.segments) hn hi unique run.blockOrder
    run.initializeAliases (FullPassSound.Gvn.initial_gvn_bitmap_empty run.initializeMarks) run.scan
  obtain ⟨resolveRun, frame, rewritten⟩ :=
    FullPassSound.Gvn.production_substitution_frame run.substitution
  -- the resolved table agrees with the scan's on every `ValId` row
  have low := resolve_subst_low (table := run.aliases.slice) (fun i hi x hx y hy => by
    change run.aliases.val[i]? = some x at hx
    change run.aliases.val[x.val]? = some y at hy
    by_cases same : x.val = i
    · rw [same, hx] at hy; exact (Option.some.inj hy).symm
    · obtain ⟨v, hv⟩ := u32_of_lt hi
      have hrow : run.aliases.val[v.val]? = some x := by rw [hv]; exact hx
      have hne : x ≠ v := fun e => same (by rw [e, hv])
      rcases inv.targetRows v x hrow hne with none | some
      · rw [none] at hy; cases hy
      · rw [some] at hy; exact (Option.some.inj hy).symm) resolveRun
  set ρ := replacementId run.resolved with hρ
  have ρ_eq : ∀ v : ssa.ValId, ρ v = run.aliases.val[v.val]?.getD v := by
    intro v
    have hlt : v.val < 2 ^ 32 := by have := v.hBounds; simpa using this
    simp only [hρ, replacementId, low v.val hlt]
    rfl
  -- `ρ` absorbs every earlier version of the table
  have absorb : ∀ (s : List ssa.ValId), AliasSub s run.aliases.val →
      ∀ x : ssa.ValId, ρ (s[x.val]?.getD x) = ρ x := by
    intro s sub x
    cases hs : s[x.val]? with
    | none => rfl
    | some w =>
      rcases sub x w hs with rfl | hw
      · rfl
      · simp only [Option.getD_some]
        rw [ρ_eq x, hw, ρ_eq w]
        simp only [Option.getD_some]
        by_cases same : w = x
        · subst same; rw [hw]; rfl
        · rcases inv.targetRows x w hw same with none | some
          · rw [none]; rfl
          · rw [some]; rfl
  -- the substituted input keeps the facts
  have substFacts : VerifiedFacts (substFn ρ run.original) ∧
      RowsFit (substFn ρ run.original).blocks.val := by
    refine substFn_preserves h rows (fun v hv => ?_) (fun G defs runG hcolG v node pos hp => ?_)
    · rw [ρ_eq v]
      cases ha : run.aliases.val[v.val]? with
      | none => exact ⟨hv, rfl⟩
      | some w =>
        simp only [Option.getD_some]
        by_cases same : w = v
        · subst same; exact ⟨hv, rfl⟩
        · obtain ⟨_, _, _, _, _, ⟨e, he, _, types, _⟩, _⟩ := inv.rows v w ha same
          have e2 := types.symm.trans (List.getElem?_eq_getElem hv)
          obtain ⟨hw, hwe⟩ := List.getElem?_eq_some_iff.mp e2
          exact ⟨hw, hwe⟩
    · rw [ρ_eq v]
      cases ha : run.aliases.val[v.val]? with
      | none => exact hp
      | some w =>
        simp only [Option.getD_some]
        by_cases same : w = v
        · subst same; exact hp
        · obtain ⟨r, c, _, ⟨x, hxo, hxr⟩, hd, hev, _⟩ := inv.rows v w ha same
          have reach := rpo_reachable run.blockOrder runG rows hn x hxo
          rw [hxr] at reach
          exact evidence_precedes h rows run.segmentGraph fits runG hcolG hd hev reach hp
  obtain ⟨hF1, rowsF1⟩ := substFacts
  have hlenS : run.scanned.val.length = run.original.blocks.val.length := by
    have := congrArg List.length inv.shape; simpa [scanShape] using this
  -- each final block is the compaction of the substituted original block
  have blockFacts : ∀ b (hb : b < run.original.blocks.val.length), ∃ cb,
      run.compacted.val[b]? = some cb ∧
      cb.id = run.original.blocks.val[b].id ∧ cb.params = run.original.blocks.val[b].params ∧
      cb.term = run.original.blocks.val[b].term ∧
      cb.instrs.val.map (substInstr ρ) = compact (retainedAt run.marks.val[b]?)
        (run.original.blocks.val[b].instrs.val.map (substInstr ρ)) := by
    intro b hb
    have hsb := List.getElem?_eq_getElem (show b < run.scanned.val.length by omega)
    have cbl := run.scan_and_compaction.2 b
    rw [hsb] at cbl
    obtain ⟨cb, hcb, cid, cpar, cterm, cins⟩ := compacted_block cbl
    obtain ⟨fid, fpar, fterm⟩ :=
      FullPassSound.Gvn.scanShape_block_frame inv.shape hsb (List.getElem?_eq_getElem hb)
    refine ⟨cb, hcb, cid.trans fid, cpar.trans fpar, cterm.trans fterm, ?_⟩
    rw [cins, ← compact_map]
    congr 1
    have hl := FullPassSound.Gvn.scanShape_instruction_count inv.shape hsb
      (List.getElem?_eq_getElem hb)
    apply List.ext_getElem?
    intro c
    simp only [List.getElem?_map]
    cases hc : run.scanned.val[b].instrs.val[c]? with
    | none =>
      have : run.original.blocks.val[b].instrs.val[c]? = none := by
        rw [List.getElem?_eq_none_iff] at hc ⊢; omega
      rw [this]
    | some ins =>
      have hat : instrAt run.scanned.val b c = some ins := by simp [instrAt, hsb, hc]
      obtain ⟨ins0, h0, _, hrel⟩ := inv.code b c ins hat
      have h0' : run.original.blocks.val[b].instrs.val[c]? = some ins0 := by
        simpa [instrAt, List.getElem?_eq_getElem hb] using h0
      rw [h0']
      simp only [Option.map_some, Option.some.injEq]
      rcases hrel with rfl | ⟨s, hs, hsub⟩
      · rfl
      · rw [instr_subst_eq hs, substInstr_comp]
        congr 1
        funext x
        exact absorb s.val hsub x
  have hlenC : run.compacted.val.length = run.original.blocks.val.length := by
    rw [← hlenS]
    apply length_eq_of_none
    intro i
    have cbl := run.scan_and_compaction.2 i
    cases hs : run.scanned.val[i]? with
    | none => rw [hs] at cbl; simp [compacted_none cbl]
    | some sb =>
      rw [hs] at cbl
      obtain ⟨cb, hcb, _⟩ := compacted_block cbl
      simp [hcb]
  have updatedEq := subst_fn_eq frame rewritten
  have hU : run.updated.blocks.val = run.compacted.val.map (substBlock ρ) := by
    rw [updatedEq, substFn_blocks_val]
  have hF1len : (substFn ρ run.original).blocks.val.length = run.original.blocks.val.length := by
    simp
  have hUlen : run.updated.blocks.val.length = run.original.blocks.val.length := by
    rw [hU, List.length_map, hlenC]
  have updAt : ∀ b (hb : b < run.original.blocks.val.length) (hg : b < run.updated.blocks.val.length),
      ∃ cb, run.updated.blocks.val[b] = substBlock ρ cb ∧
      cb.id = run.original.blocks.val[b].id ∧ cb.params = run.original.blocks.val[b].params ∧
      cb.term = run.original.blocks.val[b].term ∧
      cb.instrs.val.map (substInstr ρ) = compact (retainedAt run.marks.val[b]?)
        (run.original.blocks.val[b].instrs.val.map (substInstr ρ)) := by
    intro b hb hg
    obtain ⟨cb, hcb, rest⟩ := blockFacts b hb
    refine ⟨cb, ?_, rest⟩
    have e : run.updated.blocks.val[b]? = some (substBlock ρ cb) := by
      rw [hU, List.getElem?_map, hcb]; rfl
    exact Option.some.inj ((List.getElem?_eq_getElem hg).symm.trans e)
  have f1At : ∀ b (hb : b < (substFn ρ run.original).blocks.val.length),
      (substFn ρ run.original).blocks.val[b] =
        substBlock ρ (run.original.blocks.val[b]'(by simpa using hb)) := by
    intro b hb; simp
  have d : Deletion (substFn ρ run.original) run.updated (fun b => retainedAt run.marks.val[b]?) := {
    header := by rw [updatedEq]; rfl
    length := by rw [hUlen, hF1len]
    id := fun b hf hg => by
      obtain ⟨cb, e, cid, _⟩ := updAt b (by simpa using hf) hg
      rw [e, f1At b hf]; simpa using cid
    params := fun b hf hg => by
      obtain ⟨cb, e, _, cpar, _⟩ := updAt b (by simpa using hf) hg
      rw [e, f1At b hf]; simpa using cpar
    term := fun b hf hg => by
      obtain ⟨cb, e, _, _, cterm, _⟩ := updAt b (by simpa using hf) hg
      rw [e, f1At b hf]; simp [cterm]
    instrs := fun b hf hg => by
      obtain ⟨cb, e, _, _, _, cins⟩ := updAt b (by simpa using hf) hg
      rw [e, f1At b hf]; simpa using cins }
  -- the deleted instructions
  have markedOf : ∀ b i, retainedAt run.marks.val[b]? i = false → Marked run.marks b i :=
    fun b i hk => FullPassSound.Gvn.retainedAt_false_iff.mp hk
  have notDeleted : ∀ x : ssa.ValId,
      ¬ DeletedDef (substFn ρ run.original) (fun b => retainedAt run.marks.val[b]?) (ρ x) := by
    rintro x ⟨b, hb, i, hi, hk, hmem⟩
    have hb' : b < run.original.blocks.val.length := by simpa using hb
    have hi' : i < run.original.blocks.val[b].instrs.val.length := by simpa using hi
    have hmem' : ρ x ∈ verifierDestinations run.original.blocks.val[b].instrs.val[i] := by
      simpa using hmem
    apply run.replacement_retained h fitsI x
    exact ⟨b, i, markedOf b i hk, run.original.blocks.val[b], run.original.blocks.val[b].instrs.val[i],
      List.getElem?_eq_getElem hb', List.getElem?_eq_getElem hi', hmem'⟩
  obtain ⟨G0, _, runOrig, _⟩ := h.dom
  refine delete_preserves d hF1 rowsF1 ?_ ?_ ?_ ?_
  · -- marked instructions are keyed, so none is a charge
    intro b hb i hi hc
    by_contra hk
    have hk' : retainedAt run.marks.val[b]? i = false := by simpa using hk
    have hb' : b < run.original.blocks.val.length := by simpa using hb
    have hi' : i < run.original.blocks.val[b].instrs.val.length := by simpa using hi
    obtain ⟨blocks', atBlock, ins, entry, dst, bI, iI, shape, _, hbI, hiI, atB, atI, keyed, _⟩ :=
      run.mark_origin (markedOf b i hk')
    subst hbI hiI
    obtain ⟨other, orig, atO, atOI, _, _, tag⟩ := FullPassSound.Gvn.scanShape_instruction shape atB atI
    have hkey := (FullPassSound.Gvn.production_key_components keyed).1
    rw [hkey] at tag
    have eo : other = run.original.blocks.val[bI.val] :=
      Option.some.inj (atO.symm.trans (List.getElem?_eq_getElem hb'))
    subst eo
    have ei : orig = run.original.blocks.val[bI.val].instrs.val[iI.val] :=
      Option.some.inj (atOI.symm.trans (List.getElem?_eq_getElem hi'))
    subst ei
    have hc' : IsCharge run.original.blocks.val[bI.val].instrs.val[iI.val] := by
      have := (isCharge_subst ρ _).mp (by simpa using hc)
      exact this
    obtain ⟨cc, heq, _⟩ := hc'
    rw [heq] at tag
    simp [FullPassSound.Gvn.keyOperands] at tag
  · -- marked rows are listed by `cfg::rpo`, hence reachable
    intro G runG b hb i hi hk
    have hb' : b < run.original.blocks.val.length := by simpa using hb
    obtain ⟨⟨x, hxo, hxr⟩, _⟩ := inv.markRows b i (markedOf b i hk)
    have reach0 := rpo_reachable run.blockOrder runOrig rows hn x hxo
    rw [hxr] at reach0
    obtain ⟨G', runG', _, hss, hsl, _, _⟩ := build_segments_skeleton runOrig hF1len
      (fun i hv hw => by simp) rows rowsF1 (build_segments_small runOrig)
    cases Result.ok_injective (runG'.symm.trans runG)
    rw [gvn_blockBase_subst]
    obtain ⟨path, hw⟩ := reach0
    exact ⟨path, segmentWalk_of_edges (fun a b he => by rw [segmentEdge_congr hss hsl]; exact he) hw⟩
  · -- no kept instruction reads a deleted destination
    intro b hb i hi _ uses hu v hv
    have hb' : b < run.original.blocks.val.length := by simpa using hb
    have e := verifierInstructionUses_eq hu
    simp only [substFn_blocks_val, List.getElem_map, substBlock_instrs_val] at e
    rw [e, uses_subst] at hv
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
    exact notDeleted x
  · intro b hb uses hu v hv
    have e := verify_term_uses_eq hu
    simp only [substFn_blocks_val, List.getElem_map, substBlock_term] at e
    rw [e, termUses_subst] at hv
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
    exact notDeleted x

end Run

end BeamcProofs.Opt.Preserve
