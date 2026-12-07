import BeamcProofs.Opt.Extracted.CoreToFullSsaCaptureKeys
import BeamcProofs.Opt.Extracted.CoreToFullSsaReplacement
/-
  Front A-27: Zero-Callback Concrete Bridge for `opt.rewrite.remove_unreachable` on `CoreToFullSsa.program`

  Part 1 (`RemoveUnreachableConcrete.lean`):
  - `RuProgramWf`: purely static program well-formedness on `(p, fi, external)`.
  - `layout_makeFuns_sub` + `layout_makeFun_keys`: the program-wide `captureCounts`
    lookup is unchanged, via `CoreToFullSsa.captureCounts_set_lookup_eq_of_keys`.
  - `RuLayout.replaceInfo`: builds `CoreToFullSsa.ProgramReplaceInfo p q fi external source target`.
  - `ru_stageBoundary`: zero-callback `StageBoundary source target`.
-/
import BeamcProofs.Opt.Extracted.RemoveUnreachable
import BeamcProofs.Opt.Extracted.TcoConcrete
import BeamcProofs.Opt.FullPassSound.All12.ProductionStage

namespace BeamcProofs.Opt.Extracted.RemoveUnreachableConcrete

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Extracted (Reaches liveIndices CompactedBlock)
open BeamcProofs.Opt.Extracted.RemoveUnreachable (Layout)
open BeamcProofs.Opt.Extracted.TcoConcrete (instrMakeFun blockMakeFuns mem_of_lookup_eq_some)

/-! ### 1. Purely static program well-formedness for `opt.rewrite.remove_unreachable` -/

/-- Purely static well-formedness of `(p, fi, external)` for zero-callback
`opt.rewrite.remove_unreachable`. -/
structure RuProgramWf (p : ssa.SsaProgram) (fi : Usize) (external : Exports) : Prop where
  idMatchesIndex : ∀ (i : Nat) (f : ssa.SsaFunction),
    p.functions.val[i]? = some f → f.id.val = i
  blocksBound : ∀ f, p.functions.val[fi.val]? = some f →
    f.blocks.val.length ≤ U32.max
  instrBounds : ∀ f b ins, p.functions.val[fi.val]? = some f →
    b ∈ f.blocks.val → ins ∈ b.instrs.val →
    (∀ v ∈ CoreToFullSsa.instrDests ins, v.val < f.val_types.val.length) ∧
    (∀ v ∈ CoreToFullSsa.instrOperands ins, v.val < f.val_types.val.length)
  externalNoMod : ∀ f, p.functions.val[fi.val]? = some f →
    ∀ n a pc, external f.mod_atom.val n a = .function pc → False
  /-- Each closure index that `f` captures still occurs in a reachable block of
  `f` or in another function of the program. -/
  noDeadOnlyMakeFun : ∀ f graph, p.functions.val[fi.val]? = some f →
    opt.cfg.all_succs f = ok graph →
    ∀ idx n, (idx, n) ∈ f.blocks.val.flatMap blockMakeFuns →
      (∃ b blk, f.blocks.val[b]? = some blk ∧ Reaches graph b ∧
        ∃ m, (idx, m) ∈ blockMakeFuns blk) ∨
      ∃ (j : Nat) (g : ssa.SsaFunction), j ≠ fi.val ∧ p.functions.val[j]? = some g ∧
        ∃ m, (idx, m) ∈ g.blocks.val.flatMap blockMakeFuns

/-! ### 2. `MakeFun` lookup preservation and `ProgramReplaceInfo` -/

private theorem remapped_instr_makeFun {map : Slice U32} {oi ri : ssa.SsaInstr}
    (h : LiftEdges.RemappedInstruction map oi ri) :
    instrMakeFun oi = instrMakeFun ri := by
  rcases h.1 with ⟨_, rfl⟩ | ⟨_, _, he1, he2, _⟩
  · rfl
  · cases oi <;> cases ri <;> simp [ssa.verify.instr_edge, instrMakeFun] at he1 he2 ⊢

private theorem list_filterMap_eq_of_pointwise {α β : Type} (f g : α → Option β)
    (xs ys : List α) (hlen : xs.length = ys.length)
    (hpt : ∀ k, k < xs.length → ∃ x y, xs[k]? = some x ∧ ys[k]? = some y ∧ f x = g y) :
    xs.filterMap f = ys.filterMap g := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      obtain ⟨x', y', hx, hy, hfg⟩ := hpt 0 (by simp)
      cases Option.some.inj hx; cases Option.some.inj hy
      have htail := ih ys (by simpa using hlen) (fun k hk => by
        obtain ⟨a, b, ha, hb, heq⟩ := hpt (k + 1) (by simpa using Nat.succ_lt_succ hk)
        exact ⟨a, b, by simpa using ha, by simpa using hb, heq⟩)
      simp only [List.filterMap_cons, hfg, htail]

/-- Every retained block in `Layout f f'` has the exact same `blockMakeFuns` list as its
original block in `f`. -/
theorem layout_retained_makeFuns {f f' : ssa.SsaFunction} (layout : Layout f f')
    {i : Nat} {orig out : ssa.SsaBlock} {dest : U32}
    (horig : f.blocks.val[i]? = some orig)
    (hreach : Reaches layout.graph i)
    (hmap : layout.ids.val[i]? = some dest)
    (hout : f'.blocks.val[dest.val]? = some out) :
    blockMakeFuns out = blockMakeFuns orig := by
  obtain ⟨dest', out', _, hmap', hout', _, _, hbody, _⟩ := layout.retained horig hreach
  cases Option.some.inj (hmap'.symm.trans hmap)
  cases Option.some.inj (hout'.symm.trans hout)
  have hrows := RemoveUnreachable.remapped_instruction_rows hbody
  unfold blockMakeFuns
  exact (list_filterMap_eq_of_pointwise _ _ orig.instrs.val out.instrs.val hrows.1.symm (fun k hk => by
    obtain ⟨ins', hins', hrm⟩ := hrows.2 k orig.instrs.val[k] (List.getElem?_eq_getElem hk)
    refine ⟨orig.instrs.val[k], ins', List.getElem?_eq_getElem hk, hins', remapped_instr_makeFun (LiftEdges.remap_instruction (by rwa [← RemoveUnreachable.optimizer_remap_instruction]))⟩)).symm

/-- Every capture row of `f'` is a capture row of `f`. -/
theorem layout_makeFuns_sub {f f' : ssa.SsaFunction} (layout : Layout f f') :
    ∀ k v, (k, v) ∈ f'.blocks.val.flatMap blockMakeFuns →
      (k, v) ∈ f.blocks.val.flatMap blockMakeFuns := by
  intro k v hmem
  rw [List.mem_flatMap] at hmem ⊢
  obtain ⟨out, houtMem, hmf⟩ := hmem
  obtain ⟨j, hjlt, hjEq⟩ := List.mem_iff_getElem.mp houtMem
  have hjLive : j < (liveIndices layout.live f.blocks.val.length).length :=
    layout.rows.length_eq.symm ▸ hjlt
  have hcb : CompactedBlock f.blocks layout.ids
      (liveIndices layout.live f.blocks.val.length)[j] out := by
    simpa only [List.get_eq_getElem, hjEq] using layout.rows.get hjLive hjlt
  obtain ⟨orig, horigAt, _, _, hbody, _⟩ := hcb
  have hrows := RemoveUnreachable.remapped_instruction_rows hbody
  have hmfEq : blockMakeFuns out = blockMakeFuns orig := by
    unfold blockMakeFuns
    exact (list_filterMap_eq_of_pointwise _ _ orig.instrs.val out.instrs.val hrows.1.symm (fun k' hk' => by
      obtain ⟨ins', hins', hrm⟩ := hrows.2 k' orig.instrs.val[k'] (List.getElem?_eq_getElem hk')
      refine ⟨orig.instrs.val[k'], ins', List.getElem?_eq_getElem hk', hins', remapped_instr_makeFun (LiftEdges.remap_instruction (by rwa [← RemoveUnreachable.optimizer_remap_instruction]))⟩)).symm
  exact ⟨orig, List.mem_of_getElem? horigAt, hmfEq ▸ hmf⟩

/-- Each closure index of `f` keeps a capture row in `f'` or in another function. -/
theorem layout_makeFun_keys {p : ssa.SsaProgram} {fi : Usize} {external : Exports}
    {f f' : ssa.SsaFunction}
    (hwf : RuProgramWf p fi external)
    (hfi : p.functions.val[fi.val]? = some f)
    (layout : Layout f f') :
    ∀ k v, (k, v) ∈ f.blocks.val.flatMap blockMakeFuns →
      (∃ m, (k, m) ∈ f'.blocks.val.flatMap blockMakeFuns) ∨
      ∃ (j : Nat) (g : ssa.SsaFunction), j ≠ fi.val ∧ p.functions.val[j]? = some g ∧
        ∃ m, (k, m) ∈ g.blocks.val.flatMap blockMakeFuns := by
  intro k v hmem
  rcases hwf.noDeadOnlyMakeFun f layout.graph hfi layout.graphRun k v hmem with
    ⟨b, blk, hbAt, hreach, m, hm⟩ | other
  · obtain ⟨dest, out, _, hmap, houtAt, _, _, _, _⟩ := layout.retained hbAt hreach
    have hmfEq := layout_retained_makeFuns layout hbAt hreach hmap houtAt
    exact .inl ⟨m, List.mem_flatMap.mpr ⟨out, List.mem_of_getElem? houtAt, hmfEq.symm ▸ hm⟩⟩
  · exact .inr other

/-- Build `CoreToFullSsa.ProgramReplaceInfo` for `q = p.functions.set fi f'`. -/
theorem layout_replaceInfo {p q : ssa.SsaProgram} {fi : Usize} {external : Exports}
    {f f' : ssa.SsaFunction} {source target : Program}
    (hwf : RuProgramWf p fi external)
    (hfi : p.functions.val[fi.val]? = some f)
    (hq : q = { p with functions := p.functions.set fi f' })
    (hsrc : CoreToFullSsa.program p external = some source)
    (htgt : CoreToFullSsa.program q external = some target)
    (layout : Layout f f') :
    Nonempty (CoreToFullSsa.ProgramReplaceInfo p q fi f f' external source target) := by
  have hfMeta : f'.id = f.id ∧ f'.mod_atom = f.mod_atom ∧
      f'.conv = f.conv ∧ f'.param_types = f.param_types := by
    rw [layout.shape]; exact ⟨rfl, rfl, rfl, rfl⟩
  exact CoreToFullSsa.program_replaceFunction_info hfi hq
    hfMeta.1 hfMeta.2.1 hfMeta.2.2.1 hfMeta.2.2.2
    (CoreToFullSsa.captureCounts_set_lookup_eq_of_keys hfi hq hsrc (layout_makeFuns_sub layout)
      (layout_makeFun_keys hwf hfi layout))
    hwf.idMatchesIndex hsrc htgt

theorem set_same_function {p q : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction}
    (atFn : p.functions.val[fi.val]? = some f)
    (replace : q = { p with functions := p.functions.set fi f }) : q = p := by
  rw [replace]
  cases p with
  | mk atom_table funcs exps lits on_load records =>
    congr 1
    apply alloc.vec.Vec.ext
    simp only [alloc.vec.Vec.set_val_eq]
    have get := (List.getElem?_eq_some_iff.mp atFn).2
    rw [← get]
    exact List.set_getElem_self _

/-- Zero-callback `StageBoundary source target` for `opt.rewrite.remove_unreachable`. -/
theorem ru_stageBoundary {p q : ssa.SsaProgram} {fi : Usize} {external : Exports}
    {f f' : ssa.SsaFunction} {source target : Program}
    (hwf : RuProgramWf p fi external)
    (hfi : p.functions.val[fi.val]? = some f)
    (hq : q = { p with functions := p.functions.set fi f' })
    (hrun : opt.rewrite.remove_unreachable f = ok f')
    (hsrc : CoreToFullSsa.program p external = some source)
    (htgt : CoreToFullSsa.program q external = some target) :
    StageBoundary source target := by
  rcases RemoveUnreachable.production_layout hrun with rfl | ⟨⟨layout⟩⟩
  · have hqEq : q = p := set_same_function hfi hq
    rw [hqEq] at htgt
    cases Option.some.inj (hsrc.symm.trans htgt)
    exact StageBoundary.refl source
  · obtain ⟨info⟩ := layout_replaceInfo hwf hfi hq hsrc htgt layout
    have hatomsEq : target.atomTable = source.atomTable := by
      have h1 := (CoreToFullSsa.program_tables hsrc).1
      have h2 := (CoreToFullSsa.program_tables htgt).1
      have h3 : q.atom_table = p.atom_table := by rw [hq]
      rw [h1, h2, h3]
    refine ⟨?_, ?_, hatomsEq⟩
    · intro call
      unfold ExportedCall.entry
      cases heid : (CoreToFullSsa.programLink p).exportId call.modAtom call.funAtom call.args.length with
      | none =>
        obtain ⟨hS, hT⟩ := info.exportsEqExternal call.modAtom call.funAtom call.args.length heid
        rw [hS, hT]
      | some id =>
        obtain ⟨_, _, hfnS, hfnT⟩ := info.exportsInternal call.modAtom call.funAtom call.args.length id heid
        have hiff : (∃ pcS, source.exports call.modAtom call.funAtom call.args.length = .function pcS) ↔
            (∃ pcT, target.exports call.modAtom call.funAtom call.args.length = .function pcT) :=
          ⟨fun ⟨pcS, hs⟩ => let ⟨pcT, ht, _⟩ := hfnS pcS hs; ⟨pcT, ht⟩,
           fun ⟨pcT, ht⟩ => let ⟨pcS, hs⟩ := hfnT pcT ht; ⟨pcS, hs⟩⟩
        split
        · cases hs : source.exports call.modAtom call.funAtom call.args.length <;>
          cases ht : target.exports call.modAtom call.funAtom call.args.length
          all_goals try rfl
          · exfalso; obtain ⟨_, h'⟩ := hiff.mp ⟨_, hs⟩; rw [ht] at h'; cases h'
          · exfalso; obtain ⟨_, h'⟩ := hiff.mp ⟨_, hs⟩; rw [ht] at h'; cases h'
          · exfalso; obtain ⟨_, h'⟩ := hiff.mpr ⟨_, ht⟩; rw [hs] at h'; cases h'
          · exfalso; obtain ⟨_, h'⟩ := hiff.mpr ⟨_, ht⟩; rw [hs] at h'; cases h'
        · rfl
    · funext m idx
      simp only [funSignatures]
      cases hft : target.funs m idx with
      | none =>
        cases hfs : source.funs m idx with
        | none => rfl
        | some feS =>
          obtain ⟨feT, hft', _, _⟩ := info.funsRelS m idx feS hfs; rw [hft] at hft'; cases hft'
      | some feT =>
        obtain ⟨feS, hfs, hsig, _⟩ := info.funsRelT m idx feT hft
        simp [hfs, hsig]

end BeamcProofs.Opt.Extracted.RemoveUnreachableConcrete
