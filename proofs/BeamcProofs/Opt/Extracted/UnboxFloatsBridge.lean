/-
  Front A-21: Simulation Relation & Zero-Callback Full-Trace Refinement Bridge
  for `opt.unbox.unbox_floats` on `CoreToFullSsa.program`.

  Builds directly on `UnboxFloatsConcrete` to prove `UnboxRankedSite` coverage,
  `unboxFloats_core_fullTraceRefines`, and `unboxFloats_stageBoundary` with ZERO
  manual `links` / `StageProgress` / `PreemptionCertificate` callbacks and ZERO `*Cbv`.
-/
import BeamcProofs.Opt.Extracted.UnboxFloatsConcrete

namespace BeamcProofs.Opt.Extracted.Unbox

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize)
open ProgramSimulation ForwardRewrite LiftCfgSimulation
open InstDceFull (readArguments writeArguments)
open FullPassSound.Dce (IncomingEdges IncomingOrigin incomingAt production_incoming_edges
  referenceArms lists_reference_arm listed_reference_arm noSwitch
  production_definitions production_definition_origin production_destinations)
open FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)
open BeamcCore.Opt.InterfProofs (bmem contains_eq)
open FullPassSound.ExtractedPassFullTrace

/-! ### 1. Bundled static environment for one nontrivial `Unbox.Rewrite` -/

/-- Bundled static invariants for a nontrivial `Unbox.Rewrite p q fi facts updated count`
projected through `CoreToFullSsa.program`. -/
structure UnboxEnv {p q : ssa.SsaProgram} {fi : Usize}
    {facts updated : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : Program}
    (edit : Unbox.Rewrite p q fi facts updated count)
    (hpwf : UnboxFloatsProgramWf p fi external)
    (hsrc : CoreToFullSsa.program (funIndex := none) p external = some source)
    (htgt : CoreToFullSsa.program (funIndex := none) q external = some target) where
  info : CoreToFullSsa.ProgramReplaceInfo p q fi edit.original
    { edit.grown with blocks := edit.remapped } external source target
  cls : Classification edit.original p.literals.deref edit.kinds edit.certain
  entryBlkS : ssa.SsaBlock
  entryBlkT : ssa.SsaBlock
  entryS : edit.original.blocks.val.head? = some entryBlkS
  entryT : edit.remapped.val.head? = some entryBlkT
  entryParamsEq : entryBlkT.params.val = entryBlkS.params.val
  hgMeta : edit.grown = { edit.original with val_types := edit.grown.val_types }
  hvtLenLe : edit.original.val_types.val.length ≤ edit.grown.val_types.val.length
  hvtTake : edit.grown.val_types.val.take edit.original.val_types.val.length =
    edit.original.val_types.val
  hshadowLen : edit.shadow.val.length = edit.original.val_types.val.length
  hshadowBox : ∀ i < edit.original.val_types.val.length, ∀ iU : Usize, iU.val = i →
    opt.util.BitSet.contains edit.certain iU = ok true →
    ∀ raw, edit.kinds.val[i]? = some (.Box raw) → edit.shadow.val[i]? = some raw
  hshadowFresh : ∀ i < edit.original.val_types.val.length, ∀ iU : Usize, iU.val = i →
    opt.util.BitSet.contains edit.certain iU = ok true →
    (∀ raw, edit.kinds.val[i]? ≠ some (.Box raw)) →
    ∃ raw, edit.shadow.val[i]? = some raw ∧
      edit.original.val_types.val.length ≤ raw.val ∧
      raw.val < edit.grown.val_types.val.length ∧
      edit.grown.val_types.val[raw.val]? = some .F64
  hshadowFreshInj : ∀ i j, i < edit.original.val_types.val.length →
    j < edit.original.val_types.val.length → i ≠ j →
    ∀ iU jU : Usize, iU.val = i → jU.val = j →
    opt.util.BitSet.contains edit.certain iU = ok true →
    opt.util.BitSet.contains edit.certain jU = ok true →
    (∀ raw, edit.kinds.val[i]? ≠ some (.Box raw)) →
    (∀ raw, edit.kinds.val[j]? ≠ some (.Box raw)) →
    ∀ r1 r2, edit.shadow.val[i]? = some r1 → edit.shadow.val[j]? = some r2 → r1 ≠ r2
  hmasksLen : edit.masks.val.length = edit.original.blocks.val.length
  hmasksAt : ∀ (b : Nat) (oldBlk : ssa.SsaBlock),
    edit.original.blocks.val[b]? = some oldBlk →
    ∃ mask, edit.masks.val[b]? = some mask ∧
      mask.val.length = oldBlk.params.val.length ∧
      ∀ (k : Nat), mask.val[k]? = some true ↔
        ∃ v, oldBlk.params.val[k]? = some v ∧
          IsPhi edit.original.val_types.len edit.kinds edit.certain v
  dom : BoxReuseDom edit.original

namespace UnboxEnv

variable {p q : ssa.SsaProgram} {fi : Usize} {facts updated : opt.facts.Facts} {count : U32}
  {external : Exports} {source target : Program}
  {edit : Unbox.Rewrite p q fi facts updated count}
  {hpwf : UnboxFloatsProgramWf p fi external}
  {hsrc : CoreToFullSsa.program (funIndex := none) p external = some source}
  {htgt : CoreToFullSsa.program (funIndex := none) q external = some target}

abbrev after (_env : UnboxEnv edit hpwf hsrc htgt) : ssa.SsaFunction :=
  { edit.grown with blocks := edit.remapped }

abbrev entry (env : UnboxEnv edit hpwf hsrc htgt) : List ssa.ValId :=
  env.entryBlkS.params.val

abbrev modAtom (_env : UnboxEnv edit hpwf hsrc htgt) : Nat :=
  edit.original.mod_atom.val

abbrev base (env : UnboxEnv edit hpwf hsrc htgt) : Nat :=
  env.info.baseBefore

abbrev lenS (env : UnboxEnv edit hpwf hsrc htgt) : Nat :=
  env.info.arrS.size

abbrev lenT (env : UnboxEnv edit hpwf hsrc htgt) : Nat :=
  env.info.arrT.size

def extLayout (env : UnboxEnv edit hpwf hsrc htgt) : Relocation :=
  Bsm.hoistExtRelocation env.modAtom env.base env.base env.lenS env.lenT

theorem hgBlocks (env : UnboxEnv edit hpwf hsrc htgt) :
    edit.grown.blocks = edit.original.blocks := by
  have h := congrArg ssa.SsaFunction.blocks env.hgMeta; exact h

theorem after_modAtom (env : UnboxEnv edit hpwf hsrc htgt) :
    env.after.mod_atom = edit.original.mod_atom := by
  have h := congrArg ssa.SsaFunction.mod_atom env.hgMeta; exact h

theorem after_funAtom (env : UnboxEnv edit hpwf hsrc htgt) :
    env.after.fun_atom = edit.original.fun_atom := by
  have h := congrArg ssa.SsaFunction.fun_atom env.hgMeta; exact h

theorem after_conv (env : UnboxEnv edit hpwf hsrc htgt) :
    env.after.conv = edit.original.conv := by
  have h := congrArg ssa.SsaFunction.conv env.hgMeta; exact h

theorem after_paramTypes (env : UnboxEnv edit hpwf hsrc htgt) :
    env.after.param_types = edit.original.param_types := by
  have h := congrArg ssa.SsaFunction.param_types env.hgMeta; exact h

theorem after_retTypes (env : UnboxEnv edit hpwf hsrc htgt) :
    env.after.ret_types = edit.original.ret_types := by
  have h := congrArg ssa.SsaFunction.ret_types env.hgMeta; exact h

theorem after_valTypes_eq (env : UnboxEnv edit hpwf hsrc htgt) {i : Nat}
    (hi : i < edit.original.val_types.val.length) :
    env.after.val_types.val[i]? = edit.original.val_types.val[i]? := by
  change edit.grown.val_types.val[i]? = edit.original.val_types.val[i]?
  have htake := congrArg (fun l => l[i]?) env.hvtTake
  simpa only [List.getElem?_take_of_lt hi] using htake

/-- Construct `UnboxEnv` purely from `edit`, `hpwf`, `hsrc`, `htgt`. -/
theorem build (edit : Unbox.Rewrite p q fi facts updated count)
    (hpwf : UnboxFloatsProgramWf p fi external)
    (hsrc : CoreToFullSsa.program (funIndex := none) p external = some source)
    (htgt : CoreToFullSsa.program (funIndex := none) q external = some target) :
    Nonempty (UnboxEnv edit hpwf hsrc htgt) := by
  obtain ⟨info⟩ := edit_replace_info edit hpwf hsrc htgt
  obtain ⟨hcls⟩ := production_kinds edit.classified
  obtain ⟨dom⟩ := hpwf.boxReuseDom edit.original edit.originalAt
  obtain ⟨seeds', hseeds', hseedsVal⟩ := BeamcCore.Opt.NothrowProofs.resize_ok
    ssa.ValId.Insts.CoreCloneClone (alloc.vec.Vec.new ssa.ValId)
    edit.original.val_types.len core.num.U32.MAX rfl
  have hseedsEq : edit.seeds = seeds' := Result.ok_injective (edit.initialized.symm.trans hseeds')
  have hseedLen : edit.seeds.val.length = edit.original.val_types.val.length := by
    rw [hseedsEq, hseedsVal, BeamcCore.Opt.NothrowProofs.resize_new_val]; simp
  obtain ⟨gCur, _, hcurAt, hgMeta, hvtLenLe, _, hvtTake, hshadowLen, hshadowBox, hshadowFresh, hshadowFreshInj⟩ :=
    shadows_invariants edit.originalAt (Nat.le_refl _)
      (hpwf.valTypesBound edit.original edit.originalAt) hseedLen
      (allocate_shadows edit.shadows)
  have hgEq : edit.grown = gCur := Option.some.inj (edit.grownAt.symm.trans hcurAt)
  subst hgEq
  have hgBlocks : edit.grown.blocks = edit.original.blocks := by
    have h := congrArg ssa.SsaFunction.blocks hgMeta; exact h
  obtain ⟨hmasksLen, hmasksAt⟩ := masks_spec edit hpwf hgBlocks
  have hentS : ∃ eb, edit.original.blocks.val.head? = some eb := by
    have hf := info.funcS; unfold CoreToFullSsa.function at hf
    cases h0 : edit.original.blocks.val.head? with
    | none => rw [h0] at hf; cases hf
    | some eb => exact ⟨eb, rfl⟩
  obtain ⟨entryBlkS, hentryS⟩ := hentS
  have hold0 : edit.original.blocks.val[0]? = some entryBlkS := by
    simpa [List.head?_eq_getElem?] using hentryS
  have h0Lt : 0 < edit.grown.blocks.val.length := by
    rw [hgBlocks]; exact (List.getElem?_eq_some_iff.mp hold0).1
  obtain ⟨old0, mid0, new0, hold0', _, hnew0, ⟨hbr0⟩, ⟨htr0⟩⟩ := edit.block_layout h0Lt
  rw [hgBlocks] at hold0'
  cases Option.some.inj (hold0'.symm.trans hold0)
  have ⟨_, hentryParamsEq⟩ := entry_block_unchanged edit hpwf hold0 hnew0 hbr0 htr0
  have hentryT : edit.remapped.val.head? = some new0 := by
    simpa [List.head?_eq_getElem?] using hnew0
  exact ⟨{
    info, cls := hcls, entryBlkS, entryBlkT := new0, entryS := hentryS, entryT := hentryT,
    entryParamsEq := hentryParamsEq, hgMeta, hvtLenLe, hvtTake, hshadowLen,
    hshadowBox, hshadowFresh, hshadowFreshInj, hmasksLen, hmasksAt, dom
  }⟩

/-- Exact block layout retrieving `ExactBlockRewrite` + `TerminatorRewrite` for any block `b`. -/
theorem block_layout_exact (env : UnboxEnv edit hpwf hsrc htgt) {b : Nat}
    (hb : b < edit.original.blocks.val.length) :
    ∃ oldBlk midBlk newBlk,
      edit.original.blocks.val[b]? = some oldBlk ∧
      edit.rewritten.val[b]? = some midBlk ∧
      edit.remapped.val[b]? = some newBlk ∧
      Nonempty (ExactBlockRewrite edit.original.val_types.len edit.kinds edit.certain edit.shadow oldBlk midBlk) ∧
      Nonempty (TerminatorRewrite edit.masks edit.shadow midBlk newBlk) := by
  have hbG : b < edit.grown.blocks.val.length := by rw [env.hgBlocks]; exact hb
  have hsw1 := (exact_block_sweep edit).at_row b
  have hsw2 := (terminator_sweep edit.edges).at_row b
  rw [ite_eq_left hbG] at hsw1
  rw [alloc.vec.Vec.len_val, ite_eq_left hbG] at hsw2
  obtain ⟨oldBlk, midBlk, holdAt, hmidAt, hbr⟩ := hsw1
  obtain ⟨midBlk', newBlk, hmidAt', hnewAt, htr⟩ := hsw2
  cases Option.some.inj (hmidAt'.symm.trans hmidAt)
  rw [env.hgBlocks] at holdAt
  exact ⟨oldBlk, midBlk, newBlk, holdAt, hmidAt, hnewAt, hbr, htr⟩

/-- A `Known` value with `kinds[v] = some (.Box raw)` is defined by `.Prim [v] .FloatBox [raw] none`. -/
theorem boxDef_of_kind_box (env : UnboxEnv edit hpwf hsrc htgt) {v raw : ssa.ValId}
    (hkind : edit.kinds.val[v.val]? = some (.Box raw)) :
    IsFloatBoxDef edit.original v raw := by
  have horig := env.cls.origin v.val (.Box raw) hkind
  cases horig with
  | @instruction b pos blk ins _ _ hdefAt hblk hins hio =>
    cases hio with
    | @box dsts args _ hlenD hlenA h0A =>
      have hdefsEq : env.cls.defs = edit.defs :=
        Result.ok_injective (env.cls.defined.symm.trans edit.definitions)
      rw [hdefsEq] at hdefAt
      have hdsLen : dsts.val.length = 1 := by
        have := congrArg UScalar.val hlenD; simpa using this
      have hasLen : args.val.length = 1 := by
        have := congrArg UScalar.val hlenA; simpa using this
      cases hdvs : dsts.val with
      | nil => simp [hdvs] at hdsLen
      | cons d0 drest =>
        cases drest with
        | cons _ _ => simp [hdvs] at hdsLen
        | nil =>
          cases havs : args.val with
          | nil => simp [havs] at hasLen
          | cons a0 arest =>
            cases arest with
            | cons _ _ => simp [havs] at hasLen
            | nil =>
              rw [havs] at h0A
              simp only [List.getElem?_cons_zero, Option.some.injEq] at h0A
              subst h0A
              have horigD := production_definition_origin
                (hpwf.defsUnique edit.original edit.originalAt)
                (hpwf.defsInBounds edit.original edit.originalAt)
                edit.definitions hdefAt (by simp)
              obtain ⟨row, blk', hblk', hcases⟩ := horigD
              rcases hcases with ⟨_, _, hbad⟩ | ⟨idx', op', hop', hvMem, hsiteEq⟩
              · cases hbad
              · have hrowLt : row < 2 ^ 32 := by
                  have := (List.getElem?_eq_some_iff.mp hblk').1
                  have := hpwf.blocksBound edit.original edit.originalAt; omega
                have hidxLt : idx' < 2 ^ 32 := by
                  have := (List.getElem?_eq_some_iff.mp hop').1
                  have := hpwf.instrsBound edit.original edit.originalAt blk' (List.mem_of_getElem? hblk'); omega
                have hbEq : b.val = row := by
                  injection hsiteEq with h1 _
                  rw [h1]; change (BitVec.ofNat 32 row).toNat = row; simp; omega
                have hpEq : pos.val = idx' := by
                  injection hsiteEq with _ h2
                  rw [h2]; change (BitVec.ofNat 32 idx').toNat = idx'; simp; omega
                have hblk1 : edit.original.blocks.val[row]? = some blk := by
                  rwa [hbEq] at hblk
                have hins1 : blk.instrs.val[idx']? = some (.Prim dsts .FloatBox args none) := by
                  rwa [hpEq] at hins
                cases Option.some.inj (hblk1.symm.trans hblk')
                cases Option.some.inj (hins1.symm.trans hop')
                simp only [verifierDestinations, hdvs, List.mem_singleton] at hvMem
                subst hvMem
                exact ⟨row, idx', blk, dsts, args, hblk1, hins1, hdvs, havs⟩

/-- A `ValId` that is `Known edit.certain` and NOT `.Box _` has a fresh shadow `raw ≥ orig.val_types.len`. -/
theorem shadow_of_known_fresh (env : UnboxEnv edit hpwf hsrc htgt) {v : ssa.ValId}
    (hknown : Known edit.certain v) (hnb : ∀ raw, edit.kinds.val[v.val]? ≠ some (.Box raw)) :
    v.val < edit.original.val_types.val.length ∧
    ∃ raw, edit.shadow.val[v.val]? = some raw ∧
      edit.original.val_types.val.length ≤ raw.val ∧
      raw.val < edit.grown.val_types.val.length ∧
      edit.grown.val_types.val[raw.val]? = some .F64 := by
  have hbmem : bmem edit.certain v.val = true := by
    have h := hknown; unfold Known at h
    rw [contains_eq, cast_usize] at h
    exact Result.ok_injective h
  have ⟨hvLt, _⟩ := classification_known_props env.cls v.val hbmem
  exact ⟨hvLt, env.hshadowFresh v.val hvLt (UScalar.cast .Usize v) (cast_usize v) hknown hnb⟩

/-- A `ValId` that is `Known edit.certain` with `kinds[v] = some (.Box raw)` reuses `shadow[v] = some raw`. -/
theorem shadow_of_known_box (env : UnboxEnv edit hpwf hsrc htgt) {v raw : ssa.ValId}
    (hknown : Known edit.certain v) (hbox : edit.kinds.val[v.val]? = some (.Box raw)) :
    v.val < edit.original.val_types.val.length ∧ edit.shadow.val[v.val]? = some raw := by
  have hbmem : bmem edit.certain v.val = true := by
    have h := hknown; unfold Known at h; rw [contains_eq, cast_usize] at h
    exact Result.ok_injective h
  have ⟨hvLt, _⟩ := classification_known_props env.cls v.val hbmem
  exact ⟨hvLt, env.hshadowBox v.val hvLt (UScalar.cast .Usize v) (cast_usize v) hknown raw hbox⟩

/-- Fresh shadow slots are disjoint from all original `ValId` slots (`w.val < orig.val_types.val.length`). -/
theorem shadow_slot_ne_orig (env : UnboxEnv edit hpwf hsrc htgt) {v w raw : ssa.ValId}
    (hknown : Known edit.certain v) (hnb : ∀ r0, edit.kinds.val[v.val]? ≠ some (.Box r0))
    (hsh : edit.shadow.val[v.val]? = some raw)
    (hw : w.val < edit.original.val_types.val.length) :
    CoreToFullSsa.slot env.entry raw ≠ CoreToFullSsa.slot env.entry w := by
  intro heq
  have hrawEq := CoreToFullSsa.slot_injective env.entry heq
  obtain ⟨_, raw', hsh', hge, _, _⟩ := env.shadow_of_known_fresh hknown hnb
  cases Option.some.inj (hsh.symm.trans hsh')
  subst hrawEq
  omega

/-- Distinct non-`.Box` `Known` values have distinct fresh shadow slots. -/
theorem shadow_slot_inj (env : UnboxEnv edit hpwf hsrc htgt) {v1 v2 r1 r2 : ssa.ValId}
    (hk1 : Known edit.certain v1) (hk2 : Known edit.certain v2)
    (hnb1 : ∀ r0, edit.kinds.val[v1.val]? ≠ some (.Box r0))
    (hnb2 : ∀ r0, edit.kinds.val[v2.val]? ≠ some (.Box r0))
    (hs1 : edit.shadow.val[v1.val]? = some r1) (hs2 : edit.shadow.val[v2.val]? = some r2)
    (hslot : CoreToFullSsa.slot env.entry r1 = CoreToFullSsa.slot env.entry r2) :
    v1 = v2 := by
  have hrEq : r1 = r2 := CoreToFullSsa.slot_injective env.entry hslot
  by_contra hne
  have hvalNe : v1.val ≠ v2.val := fun h => hne (UScalar.eq_of_val_eq h)
  obtain ⟨hv1, _⟩ := env.shadow_of_known_fresh hk1 hnb1
  obtain ⟨hv2, _⟩ := env.shadow_of_known_fresh hk2 hnb2
  exact env.hshadowFreshInj v1.val v2.val hv1 hv2 hvalNe
    (UScalar.cast .Usize v1) (UScalar.cast .Usize v2) (cast_usize v1) (cast_usize v2)
    hk1 hk2 hnb1 hnb2 r1 r2 hs1 hs2 hrEq

/-- A `Known` value is NEVER in the entry block's parameters. -/
theorem known_not_in_entry (env : UnboxEnv edit hpwf hsrc htgt) {v : ssa.ValId}
    (hknown : Known edit.certain v) :
    v ∉ env.entry := by
  intro hmem
  have hbmem : bmem edit.certain v.val = true := by
    have h := hknown; unfold Known at h; rw [contains_eq, cast_usize] at h
    exact Result.ok_injective h
  obtain ⟨_, knd, hkndAt, hneNo⟩ := classification_known_props env.cls v.val hbmem
  have horig := env.cls.origin v.val knd hkndAt
  have hdefsEq : env.cls.defs = edit.defs :=
    Result.ok_injective (env.cls.defined.symm.trans edit.definitions)
  have hpd := production_definitions (hpwf.defsUnique edit.original edit.originalAt)
    (hpwf.defsInBounds edit.original edit.originalAt) edit.definitions
  have hold0 : edit.original.blocks.val[0]? = some env.entryBlkS := by
    simpa [List.head?_eq_getElem?] using env.entryS
  obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem hmem
  have hkAt : env.entryBlkS.params.val[k]? = some v := by
    rw [List.getElem?_eq_getElem hkLt, hkEq]
  have hplen : env.entryBlkS.params.val.length < 2 ^ 31 :=
    block_params_len_lt (hpwf.defsUnique edit.original edit.originalAt)
      (hpwf.defsInBounds edit.original edit.originalAt)
      (hpwf.valTypesBound edit.original edit.originalAt) (List.mem_of_getElem? hold0)
  let kU : U32 := ⟨BitVec.ofNat 32 k⟩
  have hkU : kU.val = k := by
    have hkLt' : k < env.entryBlkS.params.val.length := hkLt
    change (BitVec.ofNat 32 k).toNat = k; simp; omega
  have hdefV := hpd.param (row := 0#u32) (index := kU) hold0 (hkU ▸ hkAt)
  cases horig with
  | no => exact hneNo rfl
  | @parameter blk _ _ _ hdefAt hne0 _ _ _ =>
    rw [hdefsEq] at hdefAt
    have hEq := Option.some.inj (hdefAt.symm.trans hdefV)
    have hblk0 : blk = 0#u32 := by injection hEq
    exact hne0 hblk0
  | @instruction _ _ _ _ _ _ hdefAt _ _ _ =>
    rw [hdefsEq] at hdefAt
    have hEq := Option.some.inj (hdefAt.symm.trans hdefV)
    cases hEq

/-- A fresh shadow `raw` is NEVER in `env.entry`. -/
theorem shadow_not_in_entry (env : UnboxEnv edit hpwf hsrc htgt) {v raw : ssa.ValId}
    (hknown : Known edit.certain v) (hnb : ∀ r0, edit.kinds.val[v.val]? ≠ some (.Box r0))
    (hsh : edit.shadow.val[v.val]? = some raw) :
    raw ∉ env.entry := by
  intro hmem
  have hold0 : edit.original.blocks.val[0]? = some env.entryBlkS := by
    simpa [List.head?_eq_getElem?] using env.entryS
  have hrawLt := hpwf.defsInBounds edit.original edit.originalAt raw
    (List.mem_flatMap.mpr ⟨env.entryBlkS, List.mem_of_getElem? hold0, List.mem_append_left _ hmem⟩)
  obtain ⟨_, raw', hsh', hge, _, _⟩ := env.shadow_of_known_fresh hknown hnb
  cases Option.some.inj (hsh.symm.trans hsh')
  omega

/-- If `v ∉ entry`, then `CoreToFullSsa.slot entry v = entry.length + v.val`. -/
theorem slot_not_in_entry (entry : List ssa.ValId) {v : ssa.ValId} (hnot : v ∉ entry) :
    CoreToFullSsa.slot entry v = entry.length + v.val := by
  unfold CoreToFullSsa.slot
  have hidx : entry.idxOf? v = none := List.idxOf?_eq_none_iff.mpr hnot
  simp [hidx]

end UnboxEnv

/-! ### 2. `AlignedAt`: zero-arithmetic instruction position correspondence -/

/-- Source instruction index `pos` aligns with target instruction offset `off` in `newBlk`. -/
def AlignedAt (n : Usize) (kinds : Kinds) (cf : opt.util.BitSet) (shadow : Specret.Values)
    (oldBlk newBlk : ssa.SsaBlock) (boxes : List ssa.SsaInstr) (pos off : Nat) : Prop :=
  ∃ pre suf,
    newBlk.instrs.val = pre ++ suf ∧
    pre.length = off ∧
    ExactInstructionsRewritten n kinds cf shadow oldBlk.instrs boxes pos pre

theorem alignedAt_zero {n : Usize} {kinds : Kinds} {cf : opt.util.BitSet}
    {shadow : Specret.Values} {oldBlk midBlk newBlk : ssa.SsaBlock}
    (hbr : ExactBlockRewrite n kinds cf shadow oldBlk midBlk)
    (htr : TerminatorRewrite masks shadow midBlk newBlk) :
    AlignedAt n kinds cf shadow oldBlk newBlk hbr.boxes.val 0 hbr.boxes.val.length := by
  have hpre : ∀ {k : Nat} {out : List ssa.SsaInstr},
      ExactInstructionsRewritten n kinds cf shadow oldBlk.instrs hbr.boxes.val k out →
      ∃ suf, out = hbr.boxes.val ++ suf := by
    intro k out h
    induction h with
    | initial => exact ⟨[], by simp⟩
    | @append _ _ _ em _ _ _ ih =>
      obtain ⟨suf, rfl⟩ := ih
      exact ⟨suf ++ em, by simp [List.append_assoc]⟩
  obtain ⟨suf, hsuf⟩ := hpre hbr.code
  exact ⟨hbr.boxes.val, suf, by rw [htr.code, hsuf], rfl, .initial⟩

private theorem exactInstrs_unique {n : Usize} {kinds : Kinds} {cf : opt.util.BitSet}
    {shadow : Specret.Values} {old : Specret.Instructions} {boxes : List ssa.SsaInstr}
    {k : Nat} {p1 p2 : List ssa.SsaInstr}
    (hp1 : ExactInstructionsRewritten n kinds cf shadow old boxes k p1)
    (hp2 : ExactInstructionsRewritten n kinds cf shadow old boxes k p2) :
    p1 = p2 := by
  induction hp1 generalizing p2 with
  | initial => cases hp2; rfl
  | @append j o1 s1 e1 h1 hs1 he1 ih1 =>
    cases hp2 with
    | @append _ o2 s2 e2 h2 hs2 he2 =>
      have ho := ih1 h2; subst ho
      cases Option.some.inj (hs1.symm.trans hs2)
      have he : e1 = e2 := by
        cases he1 with
        | copied _ hnot1 =>
          cases he2 with
          | copied _ _ => rfl
          | literal hd2 h12 h02 hlt2 hcf2 hlit2 _ =>
            exact False.elim (hnot1 _ _ _ hd2 h12 h02 hlt2 hcf2 hlit2)
        | literal hd1 h11 h01 hlt1 hcf1 hlit1 hsh1 =>
          cases he2 with
          | copied _ hnot2 =>
            exact False.elim (hnot2 _ _ _ hd1 h11 h01 hlt1 hcf1 hlit1)
          | literal hd2 _ h02 _ _ hlit2 hsh2 =>
            cases Result.ok_injective (hd1.symm.trans hd2)
            cases Option.some.inj (h01.symm.trans h02)
            cases Option.some.inj (hlit1.symm.trans hlit2)
            cases Option.some.inj (hsh1.symm.trans hsh2)
            rfl
      rw [he]

private theorem exactInstrs_prefix {n : Usize} {kinds : Kinds} {cf : opt.util.BitSet}
    {shadow : Specret.Values} {old : Specret.Instructions} {boxes : List ssa.SsaInstr}
    {k : Nat} {out : List ssa.SsaInstr}
    (hfull : ExactInstructionsRewritten n kinds cf shadow old boxes k out) :
    ∀ {pos : Nat} {pre : List ssa.SsaInstr}, pos ≤ k →
      ExactInstructionsRewritten n kinds cf shadow old boxes pos pre →
      ∃ rest, out = pre ++ rest := by
  induction hfull with
  | initial =>
    intro pos pre hle hpre
    have h0 : pos = 0 := by omega
    subst h0; cases hpre; exact ⟨[], by simp⟩
  | @append j cur s e hprev _ _ ih =>
    intro pos pre hle hpre
    by_cases heq : pos = j + 1
    · subst heq
      have h := exactInstrs_unique (.append hprev ‹_› ‹_›) hpre
      exact ⟨[], by simp [h]⟩
    · obtain ⟨rest, rfl⟩ := ih (by omega) hpre
      exact ⟨rest ++ e, by simp [List.append_assoc]⟩

/-- Exact deterministic prefix lemma: given `ExactInstructionsRewritten ... k out`,
for every `pos < k` and `AlignedAt ... pos off`, `newBlk.instrs` at `off` is the
emitted sequence for `oldBlk.instrs[pos]`, and `AlignedAt ... (pos + 1) (off + emitted.length)`. -/
theorem exactInstrs_split {n : Usize} {kinds : Kinds} {cf : opt.util.BitSet}
    {shadow : Specret.Values} {old : Specret.Instructions} {boxes : List ssa.SsaInstr}
    {k : Nat} {out : List ssa.SsaInstr}
    (hfull : ExactInstructionsRewritten n kinds cf shadow old boxes k out) :
    ∀ {pos : Nat} {pre suf : List ssa.SsaInstr},
      pos ≤ k →
      out = pre ++ suf →
      ExactInstructionsRewritten n kinds cf shadow old boxes pos pre →
      (pos = k → suf = []) ∧
      (pos < k → ∃ ins emitted suf',
        old.val[pos]? = some ins ∧
        ExactInstruction n kinds cf shadow ins emitted ∧
        suf = emitted ++ suf' ∧
        ExactInstructionsRewritten n kinds cf shadow old boxes (pos + 1) (pre ++ emitted)) := by
  induction hfull with
  | initial =>
    intro pos pre suf hle hout hpre
    have hpos0 : pos = 0 := by omega
    subst hpos0
    cases hpre
    have hsuf : suf = [] := by
      have hlen : boxes.length = boxes.length + suf.length := by
        simpa [List.length_append] using congrArg List.length hout
      exact List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨fun _ => hsuf, fun h => by omega⟩
  | @append i cur ins emitted hprev hinsAt hex ih =>
    intro pos pre suf hle hout hpre
    by_cases hlt : pos < i + 1
    · by_cases hposEq : pos = i
      · subst hposEq
        have hcurEq : cur = pre := exactInstrs_unique hprev hpre
        subst hcurEq
        have hsufEq : suf = emitted := List.append_cancel_left hout.symm
        exact ⟨fun h => by omega, fun _ =>
          ⟨ins, emitted, [], hinsAt, hex, by simp [hsufEq], .append hprev hinsAt hex⟩⟩
      · have hposLt : pos < i := by omega
        obtain ⟨rest, rfl⟩ := exactInstrs_prefix hprev (by omega) hpre
        have hsufEq : suf = rest ++ emitted := by
          rw [List.append_assoc] at hout
          exact List.append_cancel_left hout.symm
        obtain ⟨_, hstep⟩ := ih (by omega) rfl hpre
        obtain ⟨ins', emitted', suf', hins', hex', hrestEq, hnextPre⟩ := hstep hposLt
        refine ⟨fun h => by omega, fun _ =>
          ⟨ins', emitted', suf' ++ emitted, hins', hex', ?_, hnextPre⟩⟩
        rw [hsufEq, hrestEq, List.append_assoc]
    · have hposEq : pos = i + 1 := by omega
      subst hposEq
      have huniq : cur ++ emitted = pre := exactInstrs_unique (.append hprev hinsAt hex) hpre
      subst huniq
      have hsuf : suf = [] := by
        have hlen := congrArg List.length hout
        simp only [List.length_append] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      exact ⟨fun _ => hsuf, fun h => by omega⟩

/-! ### 3. Simulation Relation (`UnboxRegs`, `UnboxFrameRel`, `UnboxContRel`, `UnboxRel`) & Rank -/

section SimRel

variable {World : Type}
  {p q : ssa.SsaProgram} {fi : Usize} {facts updated : opt.facts.Facts} {count : U32}
  {external : Exports} {source target : Program}
  {edit : Unbox.Rewrite p q fi facts updated count}
  {hpwf : UnboxFloatsProgramWf p fi external}
  {hsrc : CoreToFullSsa.program (funIndex := none) p external = some source}
  {htgt : CoreToFullSsa.program (funIndex := none) q external = some target}

/-- Extract the boxed `ValId` from a `.Prim [v] .FloatBox [raw] none` box instruction. -/
def boxInstrDst : ssa.SsaInstr → Option ssa.ValId
  | .Prim dsts .FloatBox _ none => dsts.val[0]?
  | _ => none

/-- Register-file invariant inside the optimized function `fi` at source point `(b, pos)`:
1. Every slot `s` that is neither a fresh shadow slot (`kinds[v] ≠ .Box _`) nor a pending
   boxed phi param agrees identically: `rS s = rT s` (this includes all reused `.Box raw` slots!).
2. Every non-`.Box` `Known` value `v` with fresh shadow `raw` satisfies the lockstep shadow invariant.
3. Every `.Box raw` `Known` value `v` that is SSA-available at `(b, pos)` (`env.dom.avail b pos v`)
   holds matching boxed/unboxed float bits:
   `∃ bits, rS (slot v) = some (.floatBits bits) ∧ rT (slot raw) = some (.f64 bits)`. -/
structure UnboxRegs (env : UnboxEnv edit hpwf hsrc htgt)
    (b pos : Nat)
    (pendingBoxes : List ssa.SsaInstr)
    (pendingLit : Option (ssa.ValId × ssa.ValId × U64))
    (rS rT : RegFile) : Prop where
  origEq : ∀ (slot : Nat),
    (∀ v raw, Known edit.certain v →
      (∀ r0, edit.kinds.val[v.val]? ≠ some (.Box r0)) →
      edit.shadow.val[v.val]? = some raw →
      slot ≠ CoreToFullSsa.slot env.entry raw) →
    (∀ v, v ∈ pendingBoxes.filterMap boxInstrDst →
      slot ≠ CoreToFullSsa.slot env.entry v) →
    rS slot = rT slot
  shadowInv : ∀ (v raw : ssa.ValId),
    Known edit.certain v →
    (∀ r0, edit.kinds.val[v.val]? ≠ some (.Box r0)) →
    edit.shadow.val[v.val]? = some raw →
    match pendingLit with
    | some (v0, _, bits) =>
      if v = v0 then rS (CoreToFullSsa.slot env.entry v) = some (.floatBits (UInt64.ofNat bits.val))
      else (rS (CoreToFullSsa.slot env.entry v) = none ∧ rT (CoreToFullSsa.slot env.entry raw) = none) ∨
        (∃ bits', rS (CoreToFullSsa.slot env.entry v) = some (.floatBits bits') ∧
          rT (CoreToFullSsa.slot env.entry raw) = some (.f64 bits'))
    | none =>
      (rS (CoreToFullSsa.slot env.entry v) = none ∧ rT (CoreToFullSsa.slot env.entry raw) = none) ∨
      (∃ bits', rS (CoreToFullSsa.slot env.entry v) = some (.floatBits bits') ∧
        rT (CoreToFullSsa.slot env.entry raw) = some (.f64 bits'))
  boxShadowInv : ∀ (v raw : ssa.ValId),
    Known edit.certain v →
    edit.kinds.val[v.val]? = some (.Box raw) →
    env.dom.avail b pos v →
    ∃ bits', rS (CoreToFullSsa.slot env.entry v) = some (.floatBits bits') ∧
      rT (CoreToFullSsa.slot env.entry raw) = some (.f64 bits')

/-- At `fi` entry `(0, 0)` (`args.length ≤ env.entry.length`), identical initial register files
satisfy `UnboxRegs env 0 0 [] none`. -/
theorem unboxRegs_entry (env : UnboxEnv edit hpwf hsrc htgt)
    {args : List FullVal} (hlen : args.length ≤ env.entry.length) :
    UnboxRegs env 0 0 [] none (fun i => args[i]?) (fun i => args[i]?) where
  origEq _ _ _ := rfl
  shadowInv v raw hknown hnb hsh := by
    left
    have hnotV := env.known_not_in_entry hknown
    have hnotR := env.shadow_not_in_entry hknown hnb hsh
    rw [UnboxEnv.slot_not_in_entry env.entry hnotV, UnboxEnv.slot_not_in_entry env.entry hnotR]
    exact ⟨List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)⟩
  boxShadowInv v raw _ hbox hav :=
    False.elim (env.dom.entry_no_box v raw (env.boxDef_of_kind_box hbox) hav)

/-- Stepping past a zero-destination instruction at `(b, pos)` preserves `UnboxRegs`. -/
theorem unboxRegs_step_noop (env : UnboxEnv edit hpwf hsrc htgt)
    {b pos : Nat} {oldBlk : ssa.SsaBlock} {ins : ssa.SsaInstr}
    {rS rT : RegFile} (hregs : UnboxRegs env b pos [] none rS rT)
    (hold : edit.original.blocks.val[b]? = some oldBlk)
    (hins : oldBlk.instrs.val[pos]? = some ins)
    (hreach : env.dom.reach b pos)
    (hnoDest : verifierDestinations ins = []) :
    UnboxRegs env b (pos + 1) [] none rS rT where
  origEq := hregs.origEq
  shadowInv := hregs.shadowInv
  boxShadowInv v raw hknown hbox hav := by
    rcases env.dom.step_instr b pos oldBlk ins v raw hold hins hreach
      (env.boxDef_of_kind_box hbox) hav with hvIn | ⟨havPrev, _⟩
    · simp [hnoDest] at hvIn
    · exact hregs.boxShadowInv v raw hknown hbox havPrev

/-- Writing the same value to a non-`Known` slot `d` (where `verifierDestinations ins = [d]`)
advances `UnboxRegs` from `(b, pos)` to `(b, pos + 1)`. -/
theorem unboxRegs_write_plain (env : UnboxEnv edit hpwf hsrc htgt)
    {b pos : Nat} {oldBlk : ssa.SsaBlock} {ins : ssa.SsaInstr}
    {rS rT : RegFile} (hregs : UnboxRegs env b pos [] none rS rT)
    (hold : edit.original.blocks.val[b]? = some oldBlk)
    (hins : oldBlk.instrs.val[pos]? = some ins)
    (hreach : env.dom.reach b pos)
    {d : ssa.ValId} (hdDest : verifierDestinations ins = [d])
    (hdLt : d.val < edit.original.val_types.val.length)
    (hnotKnown : ¬ Known edit.certain d) (val : FullVal) :
    UnboxRegs env b (pos + 1) [] none
      (rS.write (CoreToFullSsa.slot env.entry d) val)
      (rT.write (CoreToFullSsa.slot env.entry d) val) where
  origEq s hns _ := by
    unfold RegFile.write
    by_cases hs : CoreToFullSsa.slot env.entry d = s
    · simp [hs]
    · simp only [hs, ↓reduceIte]; exact hregs.origEq s hns (by simp)
  shadowInv v raw hknown hnb hsh := by
    have hneV : CoreToFullSsa.slot env.entry d ≠ CoreToFullSsa.slot env.entry v := fun h =>
      hnotKnown (CoreToFullSsa.slot_injective env.entry h.symm ▸ hknown)
    have hneR : CoreToFullSsa.slot env.entry d ≠ CoreToFullSsa.slot env.entry raw :=
      (env.shadow_slot_ne_orig hknown hnb hsh hdLt).symm
    simpa only [RegFile.write, hneV, hneR, ↓reduceIte] using hregs.shadowInv v raw hknown hnb hsh
  boxShadowInv v raw hknown hbox hav := by
    rcases env.dom.step_instr b pos oldBlk ins v raw hold hins hreach
      (env.boxDef_of_kind_box hbox) hav with hvIn | ⟨havPrev, hrawNotIn⟩
    · rw [hdDest, List.mem_singleton] at hvIn
      exact False.elim (hnotKnown (hvIn ▸ hknown))
    · have hneV : CoreToFullSsa.slot env.entry d ≠ CoreToFullSsa.slot env.entry v := fun h =>
        hnotKnown (CoreToFullSsa.slot_injective env.entry h.symm ▸ hknown)
      have hneR : CoreToFullSsa.slot env.entry d ≠ CoreToFullSsa.slot env.entry raw := fun h =>
        hrawNotIn (by rw [hdDest, List.mem_singleton]; exact (CoreToFullSsa.slot_injective env.entry h).symm)
      simpa only [RegFile.write, hneV, hneR, ↓reduceIte] using hregs.boxShadowInv v raw hknown hbox havPrev

/-- Writing a list of non-`Known` slots `ds` (with `ds = verifierDestinations ins`)
with identical values advances `UnboxRegs` from `(b, pos)` to `(b, pos + 1)`. -/
theorem unboxRegs_write_plain_list (env : UnboxEnv edit hpwf hsrc htgt)
    {b pos : Nat} {oldBlk : ssa.SsaBlock} {ins : ssa.SsaInstr}
    {rS rT : RegFile} (hregs : UnboxRegs env b pos [] none rS rT)
    (hold : edit.original.blocks.val[b]? = some oldBlk)
    (hins : oldBlk.instrs.val[pos]? = some ins)
    (hreach : env.dom.reach b pos)
    {ds : List ssa.ValId} {vals : List FullVal}
    (hdsEq : ds = verifierDestinations ins)
    (hds : ∀ d ∈ ds, d.val < edit.original.val_types.val.length ∧ ¬ Known edit.certain d) :
    UnboxRegs env b (pos + 1) [] none
      (writeArguments rS ((ds.map (CoreToFullSsa.slot env.entry)).zip vals))
      (writeArguments rT ((ds.map (CoreToFullSsa.slot env.entry)).zip vals)) := by
  have hstep : ∀ (xs : List ssa.ValId) (vs : List FullVal) (rS0 rT0 : RegFile),
      (∀ d ∈ xs, d.val < edit.original.val_types.val.length ∧ ¬ Known edit.certain d) →
      (∀ d ∈ xs, d ∈ verifierDestinations ins) →
      (∀ (slot : Nat),
        (∀ v raw, Known edit.certain v →
          (∀ r0, edit.kinds.val[v.val]? ≠ some (.Box r0)) →
          edit.shadow.val[v.val]? = some raw →
          slot ≠ CoreToFullSsa.slot env.entry raw) →
        rS0 slot = rT0 slot) →
      (∀ (v raw : ssa.ValId), Known edit.certain v →
        (∀ r0, edit.kinds.val[v.val]? ≠ some (.Box r0)) →
        edit.shadow.val[v.val]? = some raw →
        (rS0 (CoreToFullSsa.slot env.entry v) = none ∧ rT0 (CoreToFullSsa.slot env.entry raw) = none) ∨
        (∃ bits', rS0 (CoreToFullSsa.slot env.entry v) = some (.floatBits bits') ∧
          rT0 (CoreToFullSsa.slot env.entry raw) = some (.f64 bits'))) →
      (∀ (v raw : ssa.ValId), Known edit.certain v →
        edit.kinds.val[v.val]? = some (.Box raw) →
        env.dom.avail b (pos + 1) v →
        ∃ bits', rS0 (CoreToFullSsa.slot env.entry v) = some (.floatBits bits') ∧
          rT0 (CoreToFullSsa.slot env.entry raw) = some (.f64 bits')) →
      UnboxRegs env b (pos + 1) [] none
        (writeArguments rS0 ((xs.map (CoreToFullSsa.slot env.entry)).zip vs))
        (writeArguments rT0 ((xs.map (CoreToFullSsa.slot env.entry)).zip vs)) := by
    intro xs
    induction xs with
    | nil =>
      intro vs rS0 rT0 _ _ ho hs hb
      exact ⟨fun s hns _ => ho s hns, hs, hb⟩
    | cons d rest ih =>
      intro vs rS0 rT0 hxs hsub ho hs hb
      cases vs with
      | nil => exact ⟨fun s hns _ => ho s hns, hs, hb⟩
      | cons val vrest =>
        have ⟨hdLt, hdNK⟩ := hxs d (List.mem_cons_self ..)
        have hdIn : d ∈ verifierDestinations ins := hsub d (List.mem_cons_self ..)
        refine ih vrest
          (rS0.write (CoreToFullSsa.slot env.entry d) val)
          (rT0.write (CoreToFullSsa.slot env.entry d) val)
          (fun x hx => hxs x (List.mem_cons_of_mem d hx))
          (fun x hx => hsub x (List.mem_cons_of_mem d hx))
          (fun s hns => by
            unfold RegFile.write
            by_cases heq : CoreToFullSsa.slot env.entry d = s
            · simp [heq]
            · simp only [heq, ↓reduceIte]; exact ho s hns)
          (fun v raw hknown hnb hsh => by
            have hneV : CoreToFullSsa.slot env.entry d ≠ CoreToFullSsa.slot env.entry v := fun h =>
              hdNK (CoreToFullSsa.slot_injective env.entry h.symm ▸ hknown)
            have hneR : CoreToFullSsa.slot env.entry d ≠ CoreToFullSsa.slot env.entry raw :=
              (env.shadow_slot_ne_orig hknown hnb hsh hdLt).symm
            simpa only [RegFile.write, hneV, hneR, ↓reduceIte] using hs v raw hknown hnb hsh)
          (fun v raw hknown hbox hav => by
            rcases env.dom.step_instr b pos oldBlk ins v raw hold hins hreach
              (env.boxDef_of_kind_box hbox) hav with hvIn | ⟨_, hrawNotIn⟩
            · rw [← hdsEq] at hvIn
              exact False.elim ((hds v hvIn).2 hknown)
            · have hneV : CoreToFullSsa.slot env.entry d ≠ CoreToFullSsa.slot env.entry v := fun h =>
                hdNK (CoreToFullSsa.slot_injective env.entry h.symm ▸ hknown)
              have hneR : CoreToFullSsa.slot env.entry d ≠ CoreToFullSsa.slot env.entry raw := fun h =>
                hrawNotIn (CoreToFullSsa.slot_injective env.entry h ▸ hdIn)
              simpa only [RegFile.write, hneV, hneR, ↓reduceIte] using hb v raw hknown hbox hav)
  refine hstep ds vals rS rT hds (fun d hd => hdsEq ▸ hd)
    (fun s hns => hregs.origEq s hns (by simp)) hregs.shadowInv ?_
  intro v raw hknown hbox hav
  rcases env.dom.step_instr b pos oldBlk ins v raw hold hins hreach
    (env.boxDef_of_kind_box hbox) hav with hvIn | ⟨havPrev, _⟩
  · rw [← hdsEq] at hvIn
    exact False.elim ((hds v hvIn).2 hknown)
  · exact hregs.boxShadowInv v raw hknown hbox havPrev

/-- Executing a pre-existing `.Prim [v] .FloatBox [raw] none` instruction (with `Known v` and
`kinds[v] = some (.Box raw)`) in BOTH `source` and `target` advances `UnboxRegs` from
`(b, pos)` to `(b, pos + 1)` and establishes `boxShadowInv` for `v`! -/
theorem unboxRegs_write_box (env : UnboxEnv edit hpwf hsrc htgt)
    {b pos : Nat} {oldBlk : ssa.SsaBlock} {dsts args : Specret.Values}
    {v raw : ssa.ValId} {bits : UInt64}
    {rS rT : RegFile} (hregs : UnboxRegs env b pos [] none rS rT)
    (hold : edit.original.blocks.val[b]? = some oldBlk)
    (hins : oldBlk.instrs.val[pos]? = some (.Prim dsts .FloatBox args none))
    (hreach : env.dom.reach b pos)
    (hd : dsts.val = [v]) (ha : args.val = [raw])
    (hvLt : v.val < edit.original.val_types.val.length)
    (hknownV : Known edit.certain v)
    (hboxV : edit.kinds.val[v.val]? = some (.Box raw))
    (hrawT : rT (CoreToFullSsa.slot env.entry raw) = some (.f64 bits)) :
    UnboxRegs env b (pos + 1) [] none
      (rS.write (CoreToFullSsa.slot env.entry v) (.floatBits bits))
      (rT.write (CoreToFullSsa.slot env.entry v) (.floatBits bits)) where
  origEq s hns _ := by
    unfold RegFile.write
    by_cases hs : CoreToFullSsa.slot env.entry v = s
    · simp [hs]
    · simp only [hs, ↓reduceIte]; exact hregs.origEq s hns (by simp)
  shadowInv w rw hknownW hnbW hshW := by
    have hneV : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry w := fun h => by
      have hvw := CoreToFullSsa.slot_injective env.entry h
      subst hvw; exact hnbW raw hboxV
    have hneR : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry rw :=
      (env.shadow_slot_ne_orig hknownW hnbW hshW hvLt).symm
    simpa only [RegFile.write, hneV, hneR, ↓reduceIte] using hregs.shadowInv w rw hknownW hnbW hshW
  boxShadowInv w rw hknownW hboxW havW := by
    by_cases hweq : w = v
    · subst hweq
      have hrwEq : rw = raw := by
        have := Option.some.inj (hboxW.symm.trans hboxV); injection this
      subst hrwEq
      have hvNeRaw : w ≠ rw := env.dom.box_ne_raw w rw (env.boxDef_of_kind_box hboxV)
      have hslotNe : CoreToFullSsa.slot env.entry w ≠ CoreToFullSsa.slot env.entry rw := fun h =>
        hvNeRaw (CoreToFullSsa.slot_injective env.entry h)
      refine ⟨bits, by simp [RegFile.write], ?_⟩
      simpa only [RegFile.write, hslotNe, ↓reduceIte] using hrawT
    · rcases env.dom.step_instr b pos oldBlk (.Prim dsts .FloatBox args none) w rw hold hins hreach
        (env.boxDef_of_kind_box hboxW) havW with hwIn | ⟨havPrev, hrwNotIn⟩
      · simp [verifierDestinations, hd] at hwIn
        exact False.elim (hweq hwIn)
      · have hneW : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry w := fun h =>
          hweq (CoreToFullSsa.slot_injective env.entry h).symm
        have hneR : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry rw := fun h => by
          have hvEq : v = rw := CoreToFullSsa.slot_injective env.entry h
          exact hrwNotIn (by simp [verifierDestinations, hd, hvEq])
        simpa only [RegFile.write, hneW, hneR, ↓reduceIte] using hregs.boxShadowInv w rw hknownW hboxW havPrev

/-- Writing a `.Lit bits` definition `v` to both `rS` and `rT` transitions from
`UnboxRegs env b pos [] none` to `UnboxRegs env b (pos + 1) [] (some (v, raw, bits))`. -/
theorem unboxRegs_start_lit (env : UnboxEnv edit hpwf hsrc htgt)
    {b pos : Nat} {oldBlk : ssa.SsaBlock} {ins : ssa.SsaInstr}
    {rS rT : RegFile} (hregs : UnboxRegs env b pos [] none rS rT)
    (hold : edit.original.blocks.val[b]? = some oldBlk)
    (hins : oldBlk.instrs.val[pos]? = some ins)
    (hreach : env.dom.reach b pos)
    {v raw : ssa.ValId} {bits : U64}
    (hvDest : verifierDestinations ins = [v])
    (hkindV : edit.kinds.val[v.val]? = some (.Lit bits))
    (hvLt : v.val < edit.original.val_types.val.length) :
    UnboxRegs env b (pos + 1) [] (some (v, raw, bits))
      (rS.write (CoreToFullSsa.slot env.entry v) (.floatBits (UInt64.ofNat bits.val)))
      (rT.write (CoreToFullSsa.slot env.entry v) (.floatBits (UInt64.ofNat bits.val))) where
  origEq s hns _ := by
    unfold RegFile.write
    by_cases hs : CoreToFullSsa.slot env.entry v = s
    · simp [hs]
    · simp only [hs, ↓reduceIte]; exact hregs.origEq s hns (by simp)
  shadowInv w rw hknown hnb hsh := by
    dsimp only
    by_cases hweq : w = v
    · subst hweq
      simp [RegFile.write]
    · simp only [hweq, ↓reduceIte]
      have hneW : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry w := fun h =>
        hweq (CoreToFullSsa.slot_injective env.entry h.symm)
      have hneR : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry rw :=
        (env.shadow_slot_ne_orig hknown hnb hsh hvLt).symm
      simpa only [RegFile.write, hneW, hneR, ↓reduceIte] using hregs.shadowInv w rw hknown hnb hsh
  boxShadowInv w rw hknownW hboxW havW := by
    have hweq : w ≠ v := fun h => by
      subst h; rw [hkindV] at hboxW; cases hboxW
    rcases env.dom.step_instr b pos oldBlk ins w rw hold hins hreach
      (env.boxDef_of_kind_box hboxW) havW with hwIn | ⟨havPrev, hrwNotIn⟩
    · rw [hvDest, List.mem_singleton] at hwIn
      exact False.elim (hweq hwIn)
    · have hneW : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry w := fun h =>
        hweq (CoreToFullSsa.slot_injective env.entry h).symm
      have hneR : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry rw := fun h =>
        hrwNotIn (by rw [hvDest, List.mem_singleton]; exact (CoreToFullSsa.slot_injective env.entry h).symm)
      simpa only [RegFile.write, hneW, hneR, ↓reduceIte] using hregs.boxShadowInv w rw hknownW hboxW havPrev

/-- Executing the emitted `.ConstFloatBits raw bits` in `target` transitions from
`UnboxRegs env b pos [] (some (v, raw, bits))` back to `UnboxRegs env b pos [] none`! -/
theorem unboxRegs_finish_lit (env : UnboxEnv edit hpwf hsrc htgt)
    {b pos : Nat} {rS rT : RegFile} {v raw : ssa.ValId} {bits : U64}
    (hknownV : Known edit.certain v)
    (hnbV : ∀ r0, edit.kinds.val[v.val]? ≠ some (.Box r0))
    (hshV : edit.shadow.val[v.val]? = some raw)
    (hregs : UnboxRegs env b pos [] (some (v, raw, bits)) rS rT) :
    UnboxRegs env b pos [] none rS
      (rT.write (CoreToFullSsa.slot env.entry raw) (.f64 (UInt64.ofNat bits.val))) where
  origEq s hns _ := by
    have hne : CoreToFullSsa.slot env.entry raw ≠ s := (hns v raw hknownV hnbV hshV).symm
    simpa only [RegFile.write, hne, ↓reduceIte] using hregs.origEq s hns (by simp)
  shadowInv w rw hknownW hnbW hshW := by
    have hinv := hregs.shadowInv w rw hknownW hnbW hshW
    dsimp only at hinv
    by_cases hweq : w = v
    · subst hweq
      cases Option.some.inj (hshW.symm.trans hshV)
      simp only [↓reduceIte] at hinv
      right
      exact ⟨UInt64.ofNat bits.val, hinv, by simp [RegFile.write]⟩
    · simp only [hweq, ↓reduceIte] at hinv
      have hneR : CoreToFullSsa.slot env.entry raw ≠ CoreToFullSsa.slot env.entry rw := fun h =>
        hweq (env.shadow_slot_inj hknownW hknownV hnbW hnbV hshW hshV h.symm)
      simpa only [RegFile.write, hneR, ↓reduceIte] using hinv
  boxShadowInv w rw hknownW hboxW havW := by
    obtain ⟨_, _, blkv, dsts, args, hblkv, hinsv, _, ha⟩ := env.boxDef_of_kind_box hboxW
    have hrwLt : rw.val < edit.original.val_types.val.length :=
      (hpwf.usesInBounds edit.original edit.originalAt blkv (List.mem_of_getElem? hblkv)).1
        (.Prim dsts .FloatBox args none) (List.mem_of_getElem? hinsv) rw
        (by simp [allInstrOperands, ha])
    have hneR : CoreToFullSsa.slot env.entry raw ≠ CoreToFullSsa.slot env.entry rw :=
      env.shadow_slot_ne_orig hknownV hnbV hshV hrwLt
    simpa only [RegFile.write, hneR, ↓reduceIte] using hregs.boxShadowInv w rw hknownW hboxW havW

/-- Executing one `.Prim [v] .FloatBox [raw] none` in `target` pops the head of `pendingBoxes`! -/
theorem unboxRegs_box_step (env : UnboxEnv edit hpwf hsrc htgt)
    {b : Nat} {oldBlk : ssa.SsaBlock}
    {rS rT : RegFile} {dsts args : Specret.Values} {v raw : ssa.ValId}
    {rest : List ssa.SsaInstr} {bits : UInt64}
    (hold : edit.original.blocks.val[b]? = some oldBlk)
    (hreach : env.dom.reach b 0)
    (hvParam : v ∈ oldBlk.params.val)
    (hknownV : Known edit.certain v)
    (hnbV : ∀ r0, edit.kinds.val[v.val]? ≠ some (.Box r0))
    (hshV : edit.shadow.val[v.val]? = some raw)
    (hd : dsts.val = [v]) (hvLt : v.val < edit.original.val_types.val.length)
    (hregs : UnboxRegs env b 0 (.Prim dsts .FloatBox args none :: rest) none rS rT)
    (hrS : rS (CoreToFullSsa.slot env.entry v) = some (.floatBits bits)) :
    UnboxRegs env b 0 rest none rS
      (rT.write (CoreToFullSsa.slot env.entry v) (.floatBits bits)) where
  origEq s hns hnp := by
    unfold RegFile.write
    by_cases hs : CoreToFullSsa.slot env.entry v = s
    · subst hs; simpa using hrS
    · simp only [hs, ↓reduceIte]
      refine hregs.origEq s hns fun w hw => ?_
      simp only [List.filterMap_cons, boxInstrDst, hd, List.getElem?_cons_zero,
        List.mem_cons] at hw
      rcases hw with rfl | hrest
      · exact Ne.symm hs
      · exact hnp w hrest
  shadowInv w rw hknownW hnbW hshW := by
    have hneR : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry rw :=
      (env.shadow_slot_ne_orig hknownW hnbW hshW hvLt).symm
    simpa only [RegFile.write, hneR, ↓reduceIte] using hregs.shadowInv w rw hknownW hnbW hshW
  boxShadowInv w rw hknownW hboxW havW := by
    have hnotPar := env.dom.box_raw_not_param_at_avail b oldBlk w rw hold hreach
      (env.boxDef_of_kind_box hboxW) havW
    have hneR : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry rw := fun h =>
      hnotPar (CoreToFullSsa.slot_injective env.entry h ▸ hvParam)
    simpa only [RegFile.write, hneR, ↓reduceIte] using hregs.boxShadowInv w rw hknownW hboxW havW

/-- Frame relation: either in an external function (`extLayout`), or inside `fi` at
box prologue / aligned instruction or terminator / literal shadow. -/
inductive UnboxFrameRel (env : UnboxEnv edit hpwf hsrc htgt) : Frame → Frame → Prop where
  | external {fS fT : Frame} :
      FrameAgreement env.extLayout fS fT →
      UnboxFrameRel env fS fT
  | boxPrologue {fS fT : Frame} (b j : Nat) (oldBlk midBlk newBlk : ssa.SsaBlock)
      (hbr : ExactBlockRewrite edit.original.val_types.len edit.kinds edit.certain edit.shadow oldBlk midBlk)
      (htr : TerminatorRewrite edit.masks edit.shadow midBlk newBlk) :
      edit.original.blocks.val[b]? = some oldBlk →
      edit.remapped.val[b]? = some newBlk →
      env.dom.reach b 0 →
      j < hbr.boxes.val.length →
      fS.point = ⟨env.modAtom, CoreToFullSsa.blockPc edit.original env.base b⟩ →
      fT.point = ⟨env.modAtom, CoreToFullSsa.blockPc env.after env.base b + j⟩ →
      fS.handlers = [] → fT.handlers = [] →
      fS.caught = none → fT.caught = none →
      UnboxRegs env b 0 (hbr.boxes.val.drop j) none fS.regs fT.regs →
      UnboxFrameRel env fS fT
  | aligned {fS fT : Frame} (b pos off : Nat) (oldBlk midBlk newBlk : ssa.SsaBlock)
      (hbr : ExactBlockRewrite edit.original.val_types.len edit.kinds edit.certain edit.shadow oldBlk midBlk)
      (htr : TerminatorRewrite edit.masks edit.shadow midBlk newBlk) :
      edit.original.blocks.val[b]? = some oldBlk →
      edit.remapped.val[b]? = some newBlk →
      env.dom.reach b pos →
      pos ≤ oldBlk.instrs.val.length →
      AlignedAt edit.original.val_types.len edit.kinds edit.certain edit.shadow
        oldBlk newBlk hbr.boxes.val pos off →
      fS.point = ⟨env.modAtom, CoreToFullSsa.blockPc edit.original env.base b + pos⟩ →
      fT.point = ⟨env.modAtom, CoreToFullSsa.blockPc env.after env.base b + off⟩ →
      fS.handlers = [] → fT.handlers = [] →
      fS.caught = none → fT.caught = none →
      UnboxRegs env b pos [] none fS.regs fT.regs →
      UnboxFrameRel env fS fT
  | litShadow {fS fT : Frame} (b pos off : Nat) (oldBlk midBlk newBlk : ssa.SsaBlock)
      (hbr : ExactBlockRewrite edit.original.val_types.len edit.kinds edit.certain edit.shadow oldBlk midBlk)
      (htr : TerminatorRewrite edit.masks edit.shadow midBlk newBlk)
      (v raw : ssa.ValId) (bits : U64) :
      edit.original.blocks.val[b]? = some oldBlk →
      edit.remapped.val[b]? = some newBlk →
      env.dom.reach b (pos + 1) →
      pos < oldBlk.instrs.val.length →
      AlignedAt edit.original.val_types.len edit.kinds edit.certain edit.shadow
        oldBlk newBlk hbr.boxes.val (pos + 1) (off + 2) →
      newBlk.instrs.val[off + 1]? = some (.ConstFloatBits raw bits) →
      Known edit.certain v →
      (∀ r0, edit.kinds.val[v.val]? ≠ some (.Box r0)) →
      edit.shadow.val[v.val]? = some raw →
      fS.point = ⟨env.modAtom, CoreToFullSsa.blockPc edit.original env.base b + (pos + 1)⟩ →
      fT.point = ⟨env.modAtom, CoreToFullSsa.blockPc env.after env.base b + (off + 1)⟩ →
      fS.handlers = [] → fT.handlers = [] →
      fS.caught = none → fT.caught = none →
      UnboxRegs env b (pos + 1) [] (some (v, raw, bits)) fS.regs fT.regs →
      UnboxFrameRel env fS fT

/-- Continuation-frame relation: either an external continuation (`ContinuationAgreement`),
or an in-`fi` return continuation at `aligned` whose destination `ValId`s are plain (non-`Known`). -/
inductive UnboxContRel (env : UnboxEnv edit hpwf hsrc htgt) : Continuation → Continuation → Prop where
  | external {cS cT : Continuation} :
      ContinuationAgreement env.extLayout cS cT →
      UnboxContRel env cS cT
  | inFi {cS cT : Continuation} (b pos : Nat) (oldBlk : ssa.SsaBlock) (ins : ssa.SsaInstr)
      (ds : List ssa.ValId) :
      edit.original.blocks.val[b]? = some oldBlk →
      oldBlk.instrs.val[pos]? = some ins →
      env.dom.reach b pos →
      ds = verifierDestinations ins →
      (∀ (rS' rT' : RegFile), UnboxRegs env b (pos + 1) [] none rS' rT' →
        UnboxFrameRel env { cS.frame with regs := rS' } { cT.frame with regs := rT' }) →
      UnboxRegs env b pos [] none cS.frame.regs cT.frame.regs →
      cS.dst = cT.dst →
      cS.workerDsts = cT.workerDsts →
      cS.workerDsts.getD [cS.dst] = ds.map (CoreToFullSsa.slot env.entry) →
      (∀ d ∈ ds, d.val < edit.original.val_types.val.length ∧ ¬ Known edit.certain d) →
      cS.callHandler = none → cT.callHandler = none →
      UnboxContRel env cS cT

/-- Whole-state simulation relation for `opt.unbox.unbox_floats`. -/
structure UnboxRel (env : UnboxEnv edit hpwf hsrc htgt) (s t : State World) : Prop where
  frame : UnboxFrameRel env s.frame t.frame
  stack : List.Forall₂ (UnboxContRel env) s.stack t.stack
  proc : s.process = t.process

/-- 1-line stuttering rank: remaining PCs in `fi` (`boxPrologue` and `litShadow` both advance
`t.frame.point.pc` by 1 strictly inside `[base, base + lenT)`!). -/
def unboxRank (env : UnboxEnv edit hpwf hsrc htgt) (t _s : State World) : Nat :=
  env.base + env.lenT - t.frame.point.pc

end SimRel

end BeamcProofs.Opt.Extracted.Unbox
