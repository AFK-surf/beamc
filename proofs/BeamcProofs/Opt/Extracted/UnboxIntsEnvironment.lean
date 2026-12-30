import BeamcProofs.Opt.Extracted.CoreToFullSsaReplacement
import BeamcProofs.Opt.Extracted.UnboxIntsConcrete
import BeamcProofs.Opt.Extracted.UnboxFloatsBridge
import BeamcProofs.Opt.Extracted.UnboxFloatsSites

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize)
open Specret (Functions Values)
open BeamcProofs.Opt.Extracted.Unbox (allInstrOperands allTermOperands block_params_len_lt)
open BeamcProofs.Opt.Extracted.Unbox.UnboxEnv (slot_not_in_entry)
open FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)
open FullPassSound.Dce (production_definitions)
open BeamcCore.Opt.InterfProofs (bmem contains_eq)
open ProgramSimulation ForwardRewrite LiftCfgSimulation

/-- Injectivity of `CoreToFullSsa.slot entry`. -/
theorem slot_inj {entry : List ssa.ValId} (_hnodup : entry.Nodup) {v1 v2 : ssa.ValId}
    (h : CoreToFullSsa.slot entry v1 = CoreToFullSsa.slot entry v2) : v1 = v2 :=
  CoreToFullSsa.slot_injective entry h

/-! ### 1. Bundled static environment `UnboxIntsEnv` -/

/-- Bundled static invariants for a nontrivial `IntRewrite p q fi facts updated count`
projected through `CoreToFullSsa.program`. -/
structure UnboxIntsEnv {p q : ssa.SsaProgram} {fi : Usize}
    {facts updated : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : Program}
    (edit : IntRewrite p q fi facts updated count)
    (hpwf : UnboxIntsProgramCoreWf p fi facts external)
    (hsrc : CoreToFullSsa.program (funIndex := none) p external = some source)
    (htgt : CoreToFullSsa.program (funIndex := none) q external = some target) where
  info : CoreToFullSsa.ProgramReplaceInfo p q fi edit.analysis.original
    { edit.grown with blocks := edit.remapped } external source target
  entryBlkS : ssa.SsaBlock
  entryBlkT : ssa.SsaBlock
  entryS : edit.analysis.original.blocks.val.head? = some entryBlkS
  entryT : edit.remapped.val.head? = some entryBlkT
  entryParamsEq : entryBlkT.params.val = entryBlkS.params.val
  hgMeta : edit.grown = { edit.analysis.original with val_types := edit.grown.val_types }
  hvtLenLe : edit.analysis.original.val_types.val.length ≤ edit.grown.val_types.val.length
  hvtPrefix : ∀ v, v < edit.analysis.original.val_types.val.length →
    edit.grown.val_types.val[v]? = edit.analysis.original.val_types.val[v]?
  hkindLen : edit.analysis.kinds.val.length = edit.analysis.original.val_types.val.length
  hkindCl : ∀ (v : Usize), v.val < edit.analysis.original.val_types.val.length →
    ∃ k, edit.analysis.kinds.val[v.val]? = some k ∧
      opt.unbox.classify_int_value edit.analysis.original facts fi v
        edit.analysis.defs.deref edit.analysis.graph edit.analysis.edges.deref = ok k
  hclosed : Closed edit.analysis.original edit.analysis.defs edit.analysis.edges
    edit.analysis.kinds edit.analysis.live edit.analysis.original.val_types.len
  hshadowLen : edit.shadow.val.length = edit.analysis.original.val_types.val.length
  hshadowAt : ∀ (v : ssa.ValId) (k : opt.unbox.Kind),
    v.val < edit.analysis.original.val_types.val.length →
    Known edit.analysis.live v →
    edit.analysis.kinds.val[v.val]? = some k →
    ∃ raw, edit.shadow.val[v.val]? = some raw ∧
      match k with
      | .Box r => raw = r
      | _ => edit.analysis.original.val_types.val.length ≤ raw.val ∧
             raw.val < edit.grown.val_types.val.length ∧
             edit.grown.val_types.val[raw.val]? = some .I64
  hshadowInj : ∀ (v1 v2 : ssa.ValId) (k1 k2 : opt.unbox.Kind) (r1 r2 : ssa.ValId),
    v1.val < edit.analysis.original.val_types.val.length →
    v2.val < edit.analysis.original.val_types.val.length →
    Known edit.analysis.live v1 → Known edit.analysis.live v2 →
    edit.analysis.kinds.val[v1.val]? = some k1 →
    edit.analysis.kinds.val[v2.val]? = some k2 →
    (∀ x, k1 ≠ .Box x) → (∀ x, k2 ≠ .Box x) →
    edit.shadow.val[v1.val]? = some r1 →
    edit.shadow.val[v2.val]? = some r2 →
    r1 = r2 → v1 = v2
  hrewLen : edit.rewritten.val.length = edit.analysis.original.blocks.val.length
  hrewBlk : ∀ (b : Nat) oldBlk midBlk,
    edit.analysis.original.blocks.val[b]? = some oldBlk →
    edit.rewritten.val[b]? = some midBlk →
    Nonempty (IntBlockMap edit.analysis.original.val_types.val.length
      edit.analysis.kinds edit.analysis.live edit.shadow oldBlk midBlk)
  hmasksLen : edit.masks.val.length = edit.analysis.original.blocks.val.length
  hmasksIff : ∀ (b k : Nat), b < edit.masks.val.length →
    ((edit.masks.val[b]?.bind (fun m : alloc.vec.Vec Bool => m.val[k]?)) = some true ↔
      ∃ (v : Usize), v.val < edit.analysis.original.val_types.val.length ∧
        opt.util.BitSet.contains edit.analysis.live v = ok true ∧
        edit.analysis.kinds.val[v.val]? = some .Param ∧
        ∃ (bu ku : U32), bu.val = b ∧ ku.val = k ∧
          edit.analysis.defs.val[v.val]? = some (.Param bu ku))
  hnoBitOrFix : ∀ (v : Nat) (k : opt.unbox.Kind),
    edit.analysis.kinds.val[v]? = some k →
    (∀ op l r, k ≠ .BitBin op l r) ∧ (∀ op x, k ≠ .BitUn op x) ∧ k ≠ .Fix ∧
    (∀ l r, k ≠ .Div l r) ∧ (∀ l r, k ≠ .Rem l r)
  dom : IntBoxReuseDom edit.analysis.original
  factsInd : Option (IntFactsInductive edit.analysis.original facts fi)

namespace UnboxIntsEnv

variable {p q : ssa.SsaProgram} {fi : Usize} {facts updated : opt.facts.Facts} {count : U32}
  {external : Exports} {source target : Program}
  {edit : IntRewrite p q fi facts updated count}
  {hpwf : UnboxIntsProgramCoreWf p fi facts external}
  {hsrc : CoreToFullSsa.program (funIndex := none) p external = some source}
  {htgt : CoreToFullSsa.program (funIndex := none) q external = some target}

abbrev orig (_env : UnboxIntsEnv edit hpwf hsrc htgt) : ssa.SsaFunction :=
  edit.analysis.original

abbrev after (_env : UnboxIntsEnv edit hpwf hsrc htgt) : ssa.SsaFunction :=
  { edit.grown with blocks := edit.remapped }

abbrev entry (env : UnboxIntsEnv edit hpwf hsrc htgt) : List ssa.ValId :=
  env.entryBlkS.params.val

abbrev modAtom (_env : UnboxIntsEnv edit hpwf hsrc htgt) : Nat :=
  edit.analysis.original.mod_atom.val

abbrev base (env : UnboxIntsEnv edit hpwf hsrc htgt) : Nat :=
  env.info.baseBefore

abbrev lenS (env : UnboxIntsEnv edit hpwf hsrc htgt) : Nat :=
  env.info.arrS.size

abbrev lenT (env : UnboxIntsEnv edit hpwf hsrc htgt) : Nat :=
  env.info.arrT.size

def extLayout (env : UnboxIntsEnv edit hpwf hsrc htgt) : Relocation :=
  Bsm.hoistExtRelocation env.modAtom env.base env.base env.lenS env.lenT

theorem hgBlocks (env : UnboxIntsEnv edit hpwf hsrc htgt) :
    edit.grown.blocks = edit.analysis.original.blocks := by
  have h := congrArg ssa.SsaFunction.blocks env.hgMeta; exact h

theorem after_modAtom (env : UnboxIntsEnv edit hpwf hsrc htgt) :
    env.after.mod_atom = edit.analysis.original.mod_atom := by
  have h := congrArg ssa.SsaFunction.mod_atom env.hgMeta; exact h

theorem after_funAtom (env : UnboxIntsEnv edit hpwf hsrc htgt) :
    env.after.fun_atom = edit.analysis.original.fun_atom := by
  have h := congrArg ssa.SsaFunction.fun_atom env.hgMeta; exact h

theorem after_conv (env : UnboxIntsEnv edit hpwf hsrc htgt) :
    env.after.conv = edit.analysis.original.conv := by
  have h := congrArg ssa.SsaFunction.conv env.hgMeta; exact h

theorem after_paramTypes (env : UnboxIntsEnv edit hpwf hsrc htgt) :
    env.after.param_types = edit.analysis.original.param_types := by
  have h := congrArg ssa.SsaFunction.param_types env.hgMeta; exact h

theorem after_retTypes (env : UnboxIntsEnv edit hpwf hsrc htgt) :
    env.after.ret_types = edit.analysis.original.ret_types := by
  have h := congrArg ssa.SsaFunction.ret_types env.hgMeta; exact h

theorem after_valTypes_eq (env : UnboxIntsEnv edit hpwf hsrc htgt) {i : Nat}
    (hi : i < edit.analysis.original.val_types.val.length) :
    env.after.val_types.val[i]? = edit.analysis.original.val_types.val[i]? :=
  env.hvtPrefix i hi

/-- `makeFun` captures list is unchanged because `unbox_ints` only modifies
`ConstSmall`/`Add`/`Sub`/`Mul` and block params/edges; every `MakeFun` instruction is cloned verbatim. -/
private theorem int_makeFun_eq (edit : IntRewrite p q fi facts updated count)
    (hpwf : UnboxIntsProgramCoreWf p fi facts external) :
    let fn : ssa.SsaInstr → Option (Nat × Nat) := fun
      | .MakeFun _ id free => some (id.val, free.val.length) | _ => none
    (({ edit.grown with blocks := edit.remapped } : ssa.SsaFunction).blocks.val.flatMap
      fun b => b.instrs.val.filterMap fn) =
    (edit.analysis.original.blocks.val.flatMap fun b => b.instrs.val.filterMap fn) := by
  dsimp only
  let fn : ssa.SsaInstr → Option (Nat × Nat) := fun
    | .MakeFun _ id free => some (id.val, free.val.length) | _ => none
  obtain ⟨hrewLen, hrewBlk⟩ := int_blocks_rewrite edit hpwf
  have htermSweep := edit.terminators
  have hgBlks := edit.current_blocks
  have hgb : edit.grown.blocks.len.val = edit.analysis.original.blocks.val.length :=
    congrArg (fun v => v.val.length) hgBlks
  have hremLen : edit.remapped.val.length = edit.analysis.original.blocks.val.length := by
    have hlen : ∀ n, n ≤ edit.remapped.val.length → n ≤ edit.analysis.original.blocks.val.length := by
      intro n hn
      by_contra hlt
      have hge : edit.analysis.original.blocks.val.length < n := Nat.lt_of_not_le hlt
      have hbi : edit.analysis.original.blocks.val.length < edit.remapped.val.length := by omega
      have hrow := htermSweep.at_row edit.analysis.original.blocks.val.length
      rw [ite_eq_right (by omega)] at hrow
      have hsome := List.getElem?_eq_getElem hbi
      rw [hrow] at hsome
      have := (List.getElem?_eq_some_iff.mp hsome).1
      omega
    have hge2 : edit.analysis.original.blocks.val.length ≤ edit.remapped.val.length := by
      by_contra hlt
      have hbi : edit.remapped.val.length < edit.analysis.original.blocks.val.length := Nat.lt_of_not_le hlt
      have hrow := htermSweep.at_row edit.remapped.val.length
      rw [ite_eq_left (by omega)] at hrow
      obtain ⟨_, _, _, hnew, _⟩ := hrow
      have := (List.getElem?_eq_some_iff.mp hnew).1
      omega
    exact Nat.le_antisymm (hlen _ le_rfl) hge2
  -- Show each block `bi` has identical `b.instrs.val.filterMap fn`
  have hblkEq : ∀ (bi : Nat) (oldBlk newBlk : ssa.SsaBlock),
      edit.analysis.original.blocks.val[bi]? = some oldBlk →
      edit.remapped.val[bi]? = some newBlk →
      newBlk.instrs.val.filterMap fn = oldBlk.instrs.val.filterMap fn := by
    intro bi oldBlk newBlk hold hnew
    have hbiLt : bi < edit.analysis.original.blocks.val.length := (List.getElem?_eq_some_iff.mp hold).1
    have hrow := htermSweep.at_row bi
    rw [ite_eq_left (by omega)] at hrow
    obtain ⟨midBlk, newBlk', hmid, hnew', ⟨htr⟩⟩ := hrow
    cases Option.some.inj (hnew'.symm.trans hnew)
    obtain ⟨hbm⟩ := hrewBlk bi oldBlk midBlk hold hmid
    have hcode : newBlk.instrs.val = midBlk.instrs.val := congrArg (fun v => v.val) htr.code
    rw [hcode, hbm.instrsEq, List.filterMap_append]
    have hboxesNil : hbm.boxes.filterMap fn = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro ins hins
      obtain ⟨_, _, hc, _⟩ := hbm.paramEmit.boxes_origin hins
      subst hc; rfl
    rw [hboxesNil, List.nil_append]
    -- `chunks.flatten.filterMap fn = oldBlk.instrs.val.filterMap fn`
    have hflat : ∀ (xs : List ssa.SsaInstr) (cs : List (List ssa.SsaInstr)),
        cs.length = xs.length →
        (∀ (i : Nat) (x : ssa.SsaInstr) (c : List ssa.SsaInstr),
          xs[i]? = some x → cs[i]? = some c → c.filterMap fn = [x].filterMap fn) →
        cs.flatten.filterMap fn = xs.filterMap fn := by
      intro xs
      induction xs with
      | nil =>
        intro cs hlen _; cases cs with
        | nil => rfl
        | cons _ _ => simp at hlen
      | cons x rest ih =>
        intro cs hlen hall
        cases cs with
        | nil => simp at hlen
        | cons c crest =>
          simp only [List.flatten_cons, List.filterMap_append]
          have hhead := hall 0 x c rfl rfl
          have htail := ih crest (by simpa using hlen) (fun i x' c' hx hc => hall (i + 1) x' c' hx hc)
          rw [hhead, htail]
          cases hfx : fn x <;> simp [hfx]
    refine hflat oldBlk.instrs.val hbm.chunks hbm.chunksLen (fun ci oldIns ch holdIns hch => ?_)
    have hemit := hbm.chunksEmit ci oldIns ch holdIns hch
    cases hemit with
    | constEmit => rfl
    | arithEmit op =>
      unfold arithmeticRow
      split <;> [rfl; (split <;> rfl)]
    | keep _ _ => rfl
  -- Lift block-wise equality to `flatMap`
  have hflatMap : ∀ (bs1 bs2 : List ssa.SsaBlock),
      bs1.length = bs2.length →
      (∀ (i : Nat) (b1 b2 : ssa.SsaBlock), bs1[i]? = some b1 → bs2[i]? = some b2 →
        b1.instrs.val.filterMap fn = b2.instrs.val.filterMap fn) →
      (bs1.flatMap fun b => b.instrs.val.filterMap fn) =
      (bs2.flatMap fun b => b.instrs.val.filterMap fn) := by
    intro bs1
    induction bs1 with
    | nil =>
      intro bs2 hlen _; cases bs2 with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons b1 r1 ih =>
      intro bs2 hlen hall
      cases bs2 with
      | nil => simp at hlen
      | cons b2 r2 =>
        simp only [List.flatMap_cons, hall 0 b1 b2 rfl rfl,
          ih r2 (by simpa using hlen) (fun i x y hx hy => hall (i + 1) x y hx hy)]
  exact hflatMap edit.remapped.val edit.analysis.original.blocks.val hremLen
    (fun i b1 b2 h1 h2 => hblkEq i b2 b1 h2 h1)

/-- Construct `CoreToFullSsa.ProgramReplaceInfo` for an `IntRewrite`. -/
private theorem int_replace_info (edit : IntRewrite p q fi facts updated count)
    (hpwf : UnboxIntsProgramCoreWf p fi facts external)
    (hsrc : CoreToFullSsa.program (funIndex := none) p external = some source)
    (htgt : CoreToFullSsa.program (funIndex := none) q external = some target) :
    Nonempty (CoreToFullSsa.ProgramReplaceInfo p q fi edit.analysis.original
      { edit.grown with blocks := edit.remapped } external source target) := by
  obtain ⟨_, hpruned, _, _⟩ := int_rewrite_no_fix edit hpwf
  obtain ⟨_, hfnsLen, hfnsOther, _, _, _, _, hgMeta⟩ :=
    int_shadows_invariants edit hpruned (hpwf.valTypesBound _ edit.analysis.originalAt)
  have hqEq : q = { p with functions := p.functions.set fi { edit.grown with blocks := edit.remapped } } := by
    refine edit.install.trans ?_
    congr 1
    apply alloc.vec.Vec.ext
    simp only [alloc.vec.Vec.set_val_eq]
    apply List.ext_getElem
    · rw [List.length_set, List.length_set, hfnsLen]
    · intro i h1 h2
      by_cases hifi : i = fi.val
      · subst hifi
        rw [List.getElem_set_self, List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm hifi), List.getElem_set_ne (Ne.symm hifi)]
        have hEq := hfnsOther i hifi
        rw [List.getElem?_eq_getElem (by rw [List.length_set] at h1; exact h1),
            List.getElem?_eq_getElem (by rw [List.length_set] at h2; exact h2)] at hEq
        exact Option.some.inj hEq
  have hid : ({ edit.grown with blocks := edit.remapped } : ssa.SsaFunction).id = edit.analysis.original.id := by
    have h := congrArg ssa.SsaFunction.id hgMeta; exact h
  have hmod : ({ edit.grown with blocks := edit.remapped } : ssa.SsaFunction).mod_atom = edit.analysis.original.mod_atom := by
    have h := congrArg ssa.SsaFunction.mod_atom hgMeta; exact h
  have hconv : ({ edit.grown with blocks := edit.remapped } : ssa.SsaFunction).conv = edit.analysis.original.conv := by
    have h := congrArg ssa.SsaFunction.conv hgMeta; exact h
  have hpt : ({ edit.grown with blocks := edit.remapped } : ssa.SsaFunction).param_types = edit.analysis.original.param_types := by
    have h := congrArg ssa.SsaFunction.param_types hgMeta; exact h
  exact CoreToFullSsa.program_replaceFunction_info edit.analysis.originalAt hqEq hid hmod hconv hpt
    (CoreToFullSsa.captureCounts_set_lookup_eq edit.analysis.originalAt hqEq
      (fun idx => congrArg (List.lookup idx) (int_makeFun_eq edit hpwf))) hpwf.idMatchesIndex hsrc htgt

/-- Construct `UnboxIntsEnv` from `edit`, `hpwf`, `hsrc`, `htgt`, and optional static `IntFactsInductive`. -/
theorem buildWith (edit : IntRewrite p q fi facts updated count)
    (hpwf : UnboxIntsProgramCoreWf p fi facts external)
    (hsrc : CoreToFullSsa.program (funIndex := none) p external = some source)
    (htgt : CoreToFullSsa.program (funIndex := none) q external = some target)
    (factsInd : Option (IntFactsInductive edit.analysis.original facts fi)) :
    ∃ env : UnboxIntsEnv edit hpwf hsrc htgt, env.factsInd = factsInd := by
  obtain ⟨info⟩ := int_replace_info edit hpwf hsrc htgt
  obtain ⟨dom⟩ := hpwf.boxReuseDom _ edit.analysis.originalAt
  have hvtB := hpwf.valTypesBound _ edit.analysis.originalAt
  obtain ⟨_, hpruned, _, hnoBitOrFix⟩ := int_rewrite_no_fix edit hpwf
  obtain ⟨hshLen, _, _, hvtLenLe, hvtPrefix, hshadowAt, hshadowInj, hgMeta⟩ :=
    int_shadows_invariants edit hpruned hvtB
  have hinitK : edit.analysis.initialKinds.val.length = edit.analysis.original.val_types.val.length := by
    obtain ⟨out, hspec, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
      (alloc.vec.Vec.resize_spec opt.unbox.Kind.Insts.CoreCloneClone
        (alloc.vec.Vec.new opt.unbox.Kind) edit.analysis.original.val_types.len .No (by rfl))
    cases Result.ok_injective (hspec.symm.trans edit.analysis.allocateKinds)
    simp [hval, alloc.vec.Vec.new]
  obtain ⟨hkindLen, hkindCl⟩ := classify_loop_invariants hinitK edit.analysis.classify
  have hfetch : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction)
      p.functions fi = ok edit.analysis.original := by
    have hlt : fi.val < p.functions.val.length := (List.getElem?_eq_some_iff.mp edit.analysis.originalAt).1
    have hspec := alloc.vec.Vec.index_usize_spec p.functions fi hlt
    obtain ⟨v, hv, hveq⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp hspec
    have hget : p.functions.val[fi.val]? = some v := by rw [List.getElem?_eq_getElem hlt, hveq]
    cases Option.some.inj (hget.symm.trans edit.analysis.originalAt)
    exact hv
  have hclosed := edit.analysis.closed hfetch
  obtain ⟨hrewLen, hrewBlk⟩ := int_blocks_rewrite edit hpwf
  obtain ⟨hmasksLen0, hmasksIff⟩ := int_masks_invariants edit hpruned
  have hgBlks := edit.current_blocks
  have hmasksLen : edit.masks.val.length = edit.analysis.original.blocks.val.length := by
    rw [hmasksLen0, hgBlks]
  have hentS : ∃ eb, edit.analysis.original.blocks.val.head? = some eb := by
    have hf := info.funcS; unfold CoreToFullSsa.function at hf
    cases h0 : edit.analysis.original.blocks.val.head? with
    | none => rw [h0] at hf; cases hf
    | some eb => exact ⟨eb, rfl⟩
  obtain ⟨entryBlkS, hentryS⟩ := hentS
  have hold0 : edit.analysis.original.blocks.val[0]? = some entryBlkS := by
    simpa [List.head?_eq_getElem?] using hentryS
  have h0Lt : 0 < edit.analysis.original.blocks.val.length :=
    (List.getElem?_eq_some_iff.mp hold0).1
  have htermSweep := edit.terminators
  have hgb : edit.grown.blocks.len.val = edit.analysis.original.blocks.val.length :=
    congrArg (fun v => v.val.length) hgBlks
  have hrow0 := htermSweep.at_row 0
  rw [ite_eq_left (by omega)] at hrow0
  obtain ⟨mid0, new0, hmid0, hnew0, ⟨htr0⟩⟩ := hrow0
  obtain ⟨hbm0⟩ := hrewBlk 0 entryBlkS mid0 hold0 hmid0
  have hnoEntryParam : ∀ p ∈ entryBlkS.params.val,
      p.val < edit.analysis.original.val_types.val.length →
      Known edit.analysis.live p → edit.analysis.kinds.val[p.val]? ≠ some .Param := by
    intro pv hpMem hpLt _ hkP
    have huniq := hpwf.defsUnique _ edit.analysis.originalAt
    have hdefInB := hpwf.defsInBounds _ edit.analysis.originalAt
    have hdefSites := production_definitions huniq hdefInB edit.analysis.definitionSites
    obtain ⟨idx, hidxLt, hidxEq⟩ := List.getElem_of_mem hpMem
    have hpLenLt := block_params_len_lt huniq hdefInB hvtB (List.mem_of_getElem? hold0)
    have hidxLt32 : idx < 2 ^ 32 := by omega
    have hidxU : ∃ idxU : U32, idxU.val = idx :=
      ⟨UScalar.ofNatCore idx hidxLt32, rfl⟩
    obtain ⟨idxU, hidxUEq⟩ := hidxU
    have hdef0 := hdefSites.param (row := 0#u32) (index := idxU) hold0
      (by rw [hidxUEq, List.getElem?_eq_getElem hidxLt, hidxEq])
    have hpU : ∃ pu : Usize, pu.val = pv.val := ⟨UScalar.cast .Usize pv, cast_usize _⟩
    obtain ⟨pu, hpuEq⟩ := hpU
    obtain ⟨k, hkAt, hcl⟩ := hkindCl pu (by simpa [hpuEq] using hpLt)
    rw [hpuEq] at hkAt; cases Option.some.inj (hkAt.symm.trans hkP)
    obtain ⟨_, b', pos', hdefAt, hbNe0⟩ := classify_int_value_ne_no hcl (by intro h; cases h)
    rw [hpuEq] at hdefAt
    cases Option.some.inj (hdefAt.symm.trans hdef0)
    exact hbNe0 rfl
  have ⟨hmid0Params, _⟩ := hbm0.paramEmit.entry_unchanged hnoEntryParam
  have hentryParamsEq : new0.params.val = entryBlkS.params.val := by
    rw [congrArg (fun v => v.val) htr0.params, hmid0Params]
  have hentryT : edit.remapped.val.head? = some new0 := by
    simpa [List.head?_eq_getElem?] using hnew0
  exact ⟨{
    info, entryBlkS, entryBlkT := new0, entryS := hentryS, entryT := hentryT,
    entryParamsEq := hentryParamsEq, hgMeta, hvtLenLe, hvtPrefix, hkindLen,
    hkindCl := fun v hv => hkindCl v (by simpa using hv), hclosed,
    hshadowLen := hshLen, hshadowAt, hshadowInj, hrewLen, hrewBlk,
    hmasksLen, hmasksIff, hnoBitOrFix, dom, factsInd
  }, rfl⟩

/-- Construct `UnboxIntsEnv` purely from `edit`, `hpwf : UnboxIntsProgramWf`, `hsrc`, `htgt`. -/
theorem build (edit : IntRewrite p q fi facts updated count)
    (hpwf : UnboxIntsProgramWf p fi facts external)
    (hsrc : CoreToFullSsa.program (funIndex := none) p external = some source)
    (htgt : CoreToFullSsa.program (funIndex := none) q external = some target) :
    Nonempty (UnboxIntsEnv edit hpwf.toUnboxIntsProgramCoreWf hsrc htgt) := by
  obtain ⟨factsInd⟩ := hpwf.factsInductive _ edit.analysis.originalAt
  obtain ⟨env, _⟩ := buildWith edit hpwf.toUnboxIntsProgramCoreWf hsrc htgt (some factsInd)
  exact ⟨env⟩

end UnboxIntsEnv

end BeamcProofs.Opt.Extracted.UnboxScalar
