/-
  Front A-23: Concrete Zero-Callback Bridge for `opt.unbox.unbox_ints` on `CoreToFullSsa.program`

  Part 2 (`UnboxIntsBridge.lean`):
  - `UnboxIntsEnv`: bundled static environment for a nontrivial `IntRewrite` projected through
    `CoreToFullSsa.program`.
  - `IntAlignedAt`: exact target instruction index tracking across `boxes ++ chunks.flatten`.
  - `UnboxIntsRegs`: register invariant (`agree`, `shadowInv`, `boxShadowInv`, `rangeInv`).
  - `UnboxIntsFrameRel`, `UnboxIntsContRel`, `UnboxIntsRel`, `unboxIntsRank`.
  - All register-preservation lemmas (`entry`, `step_noop`, `write_plain`, `write_plain_list`,
    `write_box`, `const_step`, `arith_start`, `arith_finish`, `box_prologue_step`, `edge_write`).
-/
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
    (hsrc : CoreToFullSsa.program p external = some source)
    (htgt : CoreToFullSsa.program q external = some target) where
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
  dom : IntBoxReuseDom edit.analysis.original
  factsInd : Option (IntFactsInductive edit.analysis.original facts fi)

namespace UnboxIntsEnv

variable {p q : ssa.SsaProgram} {fi : Usize} {facts updated : opt.facts.Facts} {count : U32}
  {external : Exports} {source target : Program}
  {edit : IntRewrite p q fi facts updated count}
  {hpwf : UnboxIntsProgramCoreWf p fi facts external}
  {hsrc : CoreToFullSsa.program p external = some source}
  {htgt : CoreToFullSsa.program q external = some target}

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
    (hsrc : CoreToFullSsa.program p external = some source)
    (htgt : CoreToFullSsa.program q external = some target) :
    Nonempty (CoreToFullSsa.ProgramReplaceInfo p q fi edit.analysis.original
      { edit.grown with blocks := edit.remapped } external source target) := by
  obtain ⟨_, hfnsLen, hfnsOther, _, _, _, _, hgMeta⟩ :=
    int_shadows_invariants edit (hpwf.valTypesBound _ edit.analysis.originalAt)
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
    (int_makeFun_eq edit hpwf) hpwf.idMatchesIndex hsrc htgt

/-- Construct `UnboxIntsEnv` from `edit`, `hpwf`, `hsrc`, `htgt`, and optional static `IntFactsInductive`. -/
theorem buildWith (edit : IntRewrite p q fi facts updated count)
    (hpwf : UnboxIntsProgramCoreWf p fi facts external)
    (hsrc : CoreToFullSsa.program p external = some source)
    (htgt : CoreToFullSsa.program q external = some target)
    (factsInd : Option (IntFactsInductive edit.analysis.original facts fi)) :
    ∃ env : UnboxIntsEnv edit hpwf hsrc htgt, env.factsInd = factsInd := by
  obtain ⟨info⟩ := int_replace_info edit hpwf hsrc htgt
  obtain ⟨dom⟩ := hpwf.boxReuseDom _ edit.analysis.originalAt
  have hvtB := hpwf.valTypesBound _ edit.analysis.originalAt
  obtain ⟨hshLen, _, _, hvtLenLe, hvtPrefix, hshadowAt, hshadowInj, hgMeta⟩ :=
    int_shadows_invariants edit hvtB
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
  obtain ⟨hmasksLen0, hmasksIff⟩ := int_masks_invariants edit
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
    hmasksLen, hmasksIff, dom, factsInd
  }, rfl⟩

/-- Construct `UnboxIntsEnv` purely from `edit`, `hpwf : UnboxIntsProgramWf`, `hsrc`, `htgt`. -/
theorem build (edit : IntRewrite p q fi facts updated count)
    (hpwf : UnboxIntsProgramWf p fi facts external)
    (hsrc : CoreToFullSsa.program p external = some source)
    (htgt : CoreToFullSsa.program q external = some target) :
    Nonempty (UnboxIntsEnv edit hpwf.toUnboxIntsProgramCoreWf hsrc htgt) := by
  obtain ⟨factsInd⟩ := hpwf.factsInductive _ edit.analysis.originalAt
  obtain ⟨env, _⟩ := buildWith edit hpwf.toUnboxIntsProgramCoreWf hsrc htgt (some factsInd)
  exact ⟨env⟩

/-- Exact block layout retrieving `IntBlockMap` + `Unbox.TerminatorRewrite` for any block `b`. -/
theorem block_layout_exact (env : UnboxIntsEnv edit hpwf hsrc htgt) {b : Nat}
    (hb : b < edit.analysis.original.blocks.val.length) :
    ∃ oldBlk midBlk newBlk,
      edit.analysis.original.blocks.val[b]? = some oldBlk ∧
      edit.rewritten.val[b]? = some midBlk ∧
      edit.remapped.val[b]? = some newBlk ∧
      Nonempty (IntBlockMap edit.analysis.original.val_types.val.length
        edit.analysis.kinds edit.analysis.live edit.shadow oldBlk midBlk) ∧
      Nonempty (Unbox.TerminatorRewrite edit.masks edit.shadow midBlk newBlk) := by
  have htermSweep := edit.terminators
  have hgBlks := env.hgBlocks
  have hgb : edit.grown.blocks.len.val = edit.analysis.original.blocks.val.length :=
    congrArg (fun v => v.val.length) hgBlks
  let oldBlk := edit.analysis.original.blocks.val[b]'hb
  have hold : edit.analysis.original.blocks.val[b]? = some oldBlk := List.getElem?_eq_getElem hb
  have hrow := htermSweep.at_row b
  rw [ite_eq_left (by omega)] at hrow
  obtain ⟨midBlk, newBlk, hmid, hnew, htr⟩ := hrow
  exact ⟨oldBlk, midBlk, newBlk, hold, hmid, hnew,
    env.hrewBlk b oldBlk midBlk hold hmid, htr⟩

/-- Every `Known live v` has `v.val < nv0` and `kinds[v] = some k` with `k ≠ .No`. -/
theorem known_kind (_env : UnboxIntsEnv edit hpwf hsrc htgt) {v : ssa.ValId}
    (hkn : Known edit.analysis.live v) :
    v.val < edit.analysis.original.val_types.val.length ∧
    ∃ k, edit.analysis.kinds.val[v.val]? = some k ∧ k ≠ .No :=
  edit.analysis.live_ne_no hkn

/-- For any `Known live v` with `kinds[v] = some (.Box raw)`, `IsIntBoxDef orig v raw` holds. -/
theorem boxDef_of_kind_box (env : UnboxIntsEnv edit hpwf hsrc htgt) {v raw : ssa.ValId}
    (hvLt : v.val < edit.analysis.original.val_types.val.length)
    (hkBox : edit.analysis.kinds.val[v.val]? = some (.Box raw)) :
    IsIntBoxDef edit.analysis.original v raw := by
  have huniq := hpwf.defsUnique _ edit.analysis.originalAt
  have hdefInB := hpwf.defsInBounds _ edit.analysis.originalAt
  have hdefSites := production_definitions huniq hdefInB edit.analysis.definitionSites
  obtain ⟨k, hkAt, hcl⟩ := env.hkindCl (UScalar.cast .Usize v) (by rw [cast_usize]; exact hvLt)
  rw [cast_usize] at hkAt
  cases Option.some.inj (hkAt.symm.trans hkBox)
  obtain ⟨_, blk, idx, sb, dst, hdefAt, hblk, hins⟩ :=
    classify_int_value_ne_no hcl (by intro h; cases h)
  rw [cast_usize] at hdefAt
  have horig := FullPassSound.Dce.production_definition_origin huniq hdefInB
    edit.analysis.definitionSites hdefAt (by simp)
  obtain ⟨row, block, hrowBlk, hcase⟩ := horig
  rcases hcase with ⟨_, _, hc⟩ | ⟨index, opcode, hidxOp, hmemOp, hsiteEq⟩
  · cases hc
  · have hrowLt : row < 2 ^ 32 := by
      have := (List.getElem?_eq_some_iff.mp hrowBlk).1
      have := hpwf.blocksBound _ edit.analysis.originalAt; omega
    have hidxLt : index < 2 ^ 32 := by
      have := (List.getElem?_eq_some_iff.mp hidxOp).1
      have := hpwf.instrsBound _ edit.analysis.originalAt block (List.mem_of_getElem? hrowBlk); omega
    have hbEq : blk.val = row := by
      injection hsiteEq with h1 _
      rw [h1]; change (BitVec.ofNat 32 row).toNat = row; simp; omega
    have hpEq : idx.val = index := by
      injection hsiteEq with _ h2
      rw [h2]; change (BitVec.ofNat 32 index).toNat = index; simp; omega
    have hblk1 : edit.analysis.original.blocks.val[row]? = some sb := by rwa [hbEq] at hblk
    have hins1 : sb.instrs.val[index]? = some (.BoxI64 dst raw) := by rwa [hpEq] at hins
    cases Option.some.inj (hblk1.symm.trans hrowBlk)
    cases Option.some.inj (hins1.symm.trans hidxOp)
    simp only [verifierDestinations, List.mem_singleton] at hmemOp
    subst hmemOp
    exact ⟨row, index, sb, hblk1, hins1⟩

theorem shadow_of_known_fresh (env : UnboxIntsEnv edit hpwf hsrc htgt) {v : ssa.ValId}
    (hkn : Known edit.analysis.live v)
    (hnotBox : ∀ raw, edit.analysis.kinds.val[v.val]? ≠ some (.Box raw)) :
    ∃ raw, edit.shadow.val[v.val]? = some raw ∧
      edit.analysis.original.val_types.val.length ≤ raw.val ∧
      raw.val < edit.grown.val_types.val.length ∧
      edit.grown.val_types.val[raw.val]? = some .I64 := by
  obtain ⟨hvLt, k, hkAt, _⟩ := env.known_kind hkn
  obtain ⟨raw, hraw, hprop⟩ := env.hshadowAt v k hvLt hkn hkAt
  cases k with
  | Box r => exact absurd hkAt (hnotBox r)
  | No | Const _ | Arith _ _ _ | Param => exact ⟨raw, hraw, hprop⟩

theorem shadow_of_known_box (env : UnboxIntsEnv edit hpwf hsrc htgt) {v raw : ssa.ValId}
    (hkn : Known edit.analysis.live v)
    (hkBox : edit.analysis.kinds.val[v.val]? = some (.Box raw)) :
    edit.shadow.val[v.val]? = some raw := by
  obtain ⟨hvLt, _, _, _⟩ := env.known_kind hkn
  obtain ⟨r, hr, heq⟩ := env.hshadowAt v (.Box raw) hvLt hkn hkBox
  simpa [heq] using hr

theorem shadow_slot_ne_orig (env : UnboxIntsEnv edit hpwf hsrc htgt) {v w raw : ssa.ValId}
    (hkn : Known edit.analysis.live v)
    (hnotBox : ∀ r, edit.analysis.kinds.val[v.val]? ≠ some (.Box r))
    (hraw : edit.shadow.val[v.val]? = some raw)
    (hwLt : w.val < edit.analysis.original.val_types.val.length) :
    CoreToFullSsa.slot env.entry raw ≠ CoreToFullSsa.slot env.entry w := by
  obtain ⟨r', hr', hge, _, _⟩ := env.shadow_of_known_fresh hkn hnotBox
  cases Option.some.inj (hraw.symm.trans hr')
  intro heq
  have huniq := hpwf.defsUnique _ edit.analysis.originalAt
  have hdefInB := hpwf.defsInBounds _ edit.analysis.originalAt
  have hhold0 : edit.analysis.original.blocks.val[0]? = some env.entryBlkS := by
    simpa [List.head?_eq_getElem?] using env.entryS
  have hrawNotEntry : raw ∉ env.entry := by
    intro hmem
    have hlt := hdefInB raw (List.mem_flatMap.mpr
      ⟨env.entryBlkS, List.mem_of_getElem? hhold0, List.mem_append_left _ hmem⟩)
    omega
  rw [slot_not_in_entry env.entry hrawNotEntry] at heq
  by_cases hwMem : w ∈ env.entry
  · have hslotW : CoreToFullSsa.slot env.entry w < env.entry.length := by
      unfold CoreToFullSsa.slot
      cases hfi : env.entry.idxOf? w with
      | none => exact absurd hwMem (List.idxOf?_eq_none_iff.mp hfi)
      | some idx' => exact (List.idxOf?_eq_some_iff.mp hfi).1
    omega
  · rw [slot_not_in_entry env.entry hwMem] at heq
    omega

theorem shadow_slot_inj (env : UnboxIntsEnv edit hpwf hsrc htgt) {v1 v2 r1 r2 : ssa.ValId}
    (hkn1 : Known edit.analysis.live v1) (hkn2 : Known edit.analysis.live v2)
    (hnb1 : ∀ x, edit.analysis.kinds.val[v1.val]? ≠ some (.Box x))
    (hnb2 : ∀ x, edit.analysis.kinds.val[v2.val]? ≠ some (.Box x))
    (hr1 : edit.shadow.val[v1.val]? = some r1) (hr2 : edit.shadow.val[v2.val]? = some r2)
    (heq : CoreToFullSsa.slot env.entry r1 = CoreToFullSsa.slot env.entry r2) :
    v1 = v2 := by
  obtain ⟨hv1Lt, k1, hk1, _⟩ := env.known_kind hkn1
  obtain ⟨hv2Lt, k2, hk2, _⟩ := env.known_kind hkn2
  obtain ⟨r1', hr1', hge1, _, _⟩ := env.shadow_of_known_fresh hkn1 hnb1
  obtain ⟨r2', hr2', hge2, _, _⟩ := env.shadow_of_known_fresh hkn2 hnb2
  cases Option.some.inj (hr1.symm.trans hr1')
  cases Option.some.inj (hr2.symm.trans hr2')
  have hdefInB := hpwf.defsInBounds _ edit.analysis.originalAt
  have hhold0 : edit.analysis.original.blocks.val[0]? = some env.entryBlkS := by
    simpa [List.head?_eq_getElem?] using env.entryS
  have hnot1 : r1 ∉ env.entry := fun hmem => by
    have := hdefInB r1 (List.mem_flatMap.mpr
      ⟨env.entryBlkS, List.mem_of_getElem? hhold0, List.mem_append_left _ hmem⟩); omega
  have hnot2 : r2 ∉ env.entry := fun hmem => by
    have := hdefInB r2 (List.mem_flatMap.mpr
      ⟨env.entryBlkS, List.mem_of_getElem? hhold0, List.mem_append_left _ hmem⟩); omega
  rw [slot_not_in_entry env.entry hnot1, slot_not_in_entry env.entry hnot2] at heq
  have hrEq : r1 = r2 := UScalar.eq_of_val_eq (by omega)
  exact env.hshadowInj v1 v2 k1 k2 r1 r2 hv1Lt hv2Lt hkn1 hkn2 hk1 hk2
    (fun x hx => hnb1 x (by rw [hk1, hx])) (fun x hx => hnb2 x (by rw [hk2, hx]))
    hr1 hr2 hrEq

theorem known_not_in_entry (env : UnboxIntsEnv edit hpwf hsrc htgt) {v : ssa.ValId}
    (hkn : Known edit.analysis.live v) :
    v ∉ env.entry := by
  intro hmem
  obtain ⟨hvLt, k, hkAt, hkNe⟩ := env.known_kind hkn
  have huniq := hpwf.defsUnique _ edit.analysis.originalAt
  have hdefInB := hpwf.defsInBounds _ edit.analysis.originalAt
  have hvtB := hpwf.valTypesBound _ edit.analysis.originalAt
  have hdefSites := production_definitions huniq hdefInB edit.analysis.definitionSites
  have hhold0 : edit.analysis.original.blocks.val[0]? = some env.entryBlkS := by
    simpa [List.head?_eq_getElem?] using env.entryS
  obtain ⟨idx, hidxLt, hidxEq⟩ := List.getElem_of_mem hmem
  have hpLenLt := block_params_len_lt huniq hdefInB hvtB (List.mem_of_getElem? hhold0)
  have hidxLt32 : idx < 2 ^ 32 := by
    dsimp only [UnboxIntsEnv.entry] at hidxLt; omega
  have hidxU : ∃ idxU : U32, idxU.val = idx :=
    ⟨UScalar.ofNatCore idx hidxLt32, rfl⟩
  obtain ⟨idxU, hidxUEq⟩ := hidxU
  have hdef0 := hdefSites.param (row := 0#u32) (index := idxU) hhold0
    (by rw [hidxUEq, List.getElem?_eq_getElem hidxLt, hidxEq])
  obtain ⟨k', hk', hcl⟩ := env.hkindCl (UScalar.cast .Usize v) (by rw [cast_usize]; exact hvLt)
  rw [cast_usize] at hk'; cases Option.some.inj (hk'.symm.trans hkAt)
  obtain ⟨_, hcls⟩ := classify_int_value_ne_no hcl hkNe
  cases k with
  | No => exact hkNe rfl
  | Param =>
    obtain ⟨b', _, hdefAt, hbNe0⟩ := hcls
    rw [cast_usize] at hdefAt
    cases Option.some.inj (hdefAt.symm.trans hdef0)
    exact hbNe0 rfl
  | Const _ =>
    obtain ⟨_, _, _, _, hdefAt, _, _⟩ := hcls
    rw [cast_usize] at hdefAt
    cases Option.some.inj (hdefAt.symm.trans hdef0)
  | Box _ =>
    obtain ⟨_, _, _, _, hdefAt, _, _⟩ := hcls
    rw [cast_usize] at hdefAt
    cases Option.some.inj (hdefAt.symm.trans hdef0)
  | Arith _ _ _ =>
    obtain ⟨_, _, _, _, hdefAt, _, _, _⟩ := hcls
    rw [cast_usize] at hdefAt
    cases Option.some.inj (hdefAt.symm.trans hdef0)

theorem shadow_not_in_entry (env : UnboxIntsEnv edit hpwf hsrc htgt) {v raw : ssa.ValId}
    (hkn : Known edit.analysis.live v)
    (hnb : ∀ x, edit.analysis.kinds.val[v.val]? ≠ some (.Box x))
    (hraw : edit.shadow.val[v.val]? = some raw) :
    raw ∉ env.entry := by
  obtain ⟨r', hr', hge, _, _⟩ := env.shadow_of_known_fresh hkn hnb
  cases Option.some.inj (hraw.symm.trans hr')
  intro hmem
  have hhold0 : edit.analysis.original.blocks.val[0]? = some env.entryBlkS := by
    simpa [List.head?_eq_getElem?] using env.entryS
  have hlt := hpwf.defsInBounds _ edit.analysis.originalAt raw
    (List.mem_flatMap.mpr ⟨env.entryBlkS, List.mem_of_getElem? hhold0, List.mem_append_left _ hmem⟩)
  omega

/-- Target instruction offset corresponding to source instruction `pos` in a block with
`boxes` and `chunks`. -/
def intTargetOffset (boxes : List ssa.SsaInstr) (chunks : List (List ssa.SsaInstr)) (pos : Nat) : Nat :=
  boxes.length + (chunks.take pos).flatten.length

theorem intTargetOffset_zero (boxes : List ssa.SsaInstr) (chunks : List (List ssa.SsaInstr)) :
    intTargetOffset boxes chunks 0 = boxes.length := by
  simp [intTargetOffset]

theorem intTargetOffset_succ {boxes : List ssa.SsaInstr} {chunks : List (List ssa.SsaInstr)}
    {pos : Nat} {ch : List ssa.SsaInstr} (hch : chunks[pos]? = some ch) :
    intTargetOffset boxes chunks (pos + 1) = intTargetOffset boxes chunks pos + ch.length := by
  simp [intTargetOffset, List.take_add_one, hch, Nat.add_assoc]

theorem intTargetOffset_end {boxes : List ssa.SsaInstr} {chunks : List (List ssa.SsaInstr)}
    {oldLen : Nat} (hlen : chunks.length = oldLen) :
    intTargetOffset boxes chunks oldLen = (boxes ++ chunks.flatten).length := by
  simp [intTargetOffset, ← hlen]

theorem intTargetOffset_getElem {boxes : List ssa.SsaInstr} {chunks : List (List ssa.SsaInstr)}
    {pos k : Nat} {ch : List ssa.SsaInstr} {ins : ssa.SsaInstr}
    (hch : chunks[pos]? = some ch) (hk : ch[k]? = some ins) :
    (boxes ++ chunks.flatten)[intTargetOffset boxes chunks pos + k]? = some ins := by
  have hposLt : pos < chunks.length := (List.getElem?_eq_some_iff.mp hch).1
  have hkLt : k < ch.length := (List.getElem?_eq_some_iff.mp hk).1
  have hsplit : chunks = chunks.take pos ++ ch :: chunks.drop (pos + 1) := by
    have h1 := List.take_append_drop pos chunks
    have h2 : chunks.drop pos = ch :: chunks.drop (pos + 1) := by
      rw [List.drop_eq_getElem_cons hposLt]
      have hchEq : chunks[pos]'hposLt = ch := Option.some.inj ((List.getElem?_eq_getElem hposLt).symm.trans hch)
      rw [hchEq]
    rw [← h2]; exact h1.symm
  conv_lhs => arg 1; rw [hsplit]
  simp only [intTargetOffset, List.flatten_append, List.flatten_cons, ← List.append_assoc]
  have hlen1 : boxes.length + (chunks.take pos).flatten.length + k <
      ((boxes ++ (chunks.take pos).flatten) ++ ch).length := by
    simp only [List.length_append]; omega
  rw [List.getElem?_append_left hlen1]
  have hlen2 : (boxes ++ (chunks.take pos).flatten).length ≤
      boxes.length + (chunks.take pos).flatten.length + k := by
    simp only [List.length_append]; omega
  rw [List.getElem?_append_right hlen2]
  have hsub : boxes.length + (chunks.take pos).flatten.length + k -
      (boxes ++ (chunks.take pos).flatten).length = k := by
    simp only [List.length_append]; omega
  rw [hsub]; exact hk

/-! ### 2. Register relation `UnboxIntsRegs` with built-in static range invariant -/

/-- Optional static range invariants carried when `env.factsInd = some ind`.
Vacuously `True` when `env.factsInd = none` (runtime `FactRuntime` mode). -/
structure UnboxIntsStaticFacts (env : UnboxIntsEnv edit hpwf hsrc htgt)
    (ind : IntFactsInductive edit.analysis.original facts fi)
    (b pos : Nat) (sRegs tRegs : RegFile) : Prop where
  exec : ind.exec b
  rangeInv : ∀ (v raw : ssa.ValId) (a : Int64),
    Known edit.analysis.live v →
    edit.shadow.val[v.val]? = some raw →
    (∀ r, edit.analysis.kinds.val[v.val]? = some (.Box r) → env.dom.avail b pos v) →
    tRegs (CoreToFullSsa.slot env.entry raw) = some (.i64 a) →
    ∀ vf lo hi, opt.facts.Facts.val facts fi v = ok vf →
      opt.facts.int_range vf = ok (some (lo, hi)) →
      lo.val ≤ a.toInt ∧ a.toInt ≤ hi.val
  i64RangeInv : ∀ (v : ssa.ValId) (a : Int64),
    sRegs (CoreToFullSsa.slot env.entry v) = some (.i64 a) →
    ∀ vf lo hi, opt.facts.Facts.val facts fi v = ok vf →
      opt.facts.int_range vf = ok (some (lo, hi)) →
      lo.val ≤ a.toInt ∧ a.toInt ≤ hi.val

structure UnboxIntsRegs (env : UnboxIntsEnv edit hpwf hsrc htgt)
    (b pos : Nat) (sRegs tRegs : RegFile) : Prop where
  reach : env.dom.reach b pos
  agree : ∀ s < env.entry.length + edit.analysis.original.val_types.val.length, sRegs s = tRegs s
  shadowInv : ∀ (v raw : ssa.ValId),
    Known edit.analysis.live v →
    (∀ r, edit.analysis.kinds.val[v.val]? ≠ some (.Box r)) →
    edit.shadow.val[v.val]? = some raw →
    tRegs (CoreToFullSsa.slot env.entry raw) = none ∨
      ∃ a : Int64, tRegs (CoreToFullSsa.slot env.entry raw) = some (.i64 a) ∧
        sRegs (CoreToFullSsa.slot env.entry v) = some (.int a.toInt)
  boxShadowInv : ∀ (v raw : ssa.ValId),
    Known edit.analysis.live v →
    edit.analysis.kinds.val[v.val]? = some (.Box raw) →
    env.dom.avail b pos v →
    tRegs (CoreToFullSsa.slot env.entry raw) = none ∨
      ∃ a : Int64, tRegs (CoreToFullSsa.slot env.entry raw) = some (.i64 a) ∧
        sRegs (CoreToFullSsa.slot env.entry v) = some (.int a.toInt)
  staticFacts : ∀ ind, env.factsInd = some ind →
    UnboxIntsStaticFacts env ind b pos sRegs tRegs

theorem slot_lt_orig_bound (env : UnboxIntsEnv edit hpwf hsrc htgt) {v : ssa.ValId}
    (hvLt : v.val < edit.analysis.original.val_types.val.length) :
    CoreToFullSsa.slot env.entry v < env.entry.length + edit.analysis.original.val_types.val.length := by
  unfold CoreToFullSsa.slot
  cases h : env.entry.idxOf? v with
  | none => dsimp only; omega
  | some idx =>
    dsimp only
    have hlt := (List.idxOf?_eq_some_iff.mp h).1
    omega

theorem operand_read_agree (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {b pos : Nat} {sRegs tRegs : RegFile} (hr : UnboxIntsRegs env b pos sRegs tRegs)
    {v : ssa.ValId} (hvLt : v.val < edit.analysis.original.val_types.val.length) :
    (CoreToFullSsa.operand env.entry v).read sRegs =
    (CoreToFullSsa.operand env.entry v).read tRegs := by
  simp only [CoreToFullSsa.operand, Operand.read]
  exact hr.agree _ (env.slot_lt_orig_bound hvLt)

theorem unboxIntsRegs_entry (env : UnboxIntsEnv edit hpwf hsrc htgt) (args : List FullVal)
    (hlen : args.length ≤ env.entry.length) :
    UnboxIntsRegs env 0 0 (fun i => args[i]?) (fun i => args[i]?) := by
  have hofNone : ∀ s, env.entry.length ≤ s → args[s]? = none := by
    intro s hs; exact List.getElem?_eq_none (by omega)
  have hhold0 : edit.analysis.original.blocks.val[0]? = some env.entryBlkS := by
    simpa [List.head?_eq_getElem?] using env.entryS
  have hposLen : edit.analysis.original.blocks.val.length > 0 :=
    (List.getElem?_eq_some_iff.mp hhold0).1
  refine ⟨env.dom.reach_entry, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro v raw hkn hnb hraw
    have hrawNot := env.shadow_not_in_entry hkn hnb hraw
    left; rw [slot_not_in_entry env.entry hrawNot, hofNone _ (by omega)]
  · intro v raw hkn hkBox hav
    obtain ⟨hvLt, _, _, _⟩ := env.known_kind hkn
    exact absurd hav (env.dom.entry_init v raw (env.boxDef_of_kind_box hvLt hkBox))
  · intro ind _
    refine ⟨ind.execEntry hposLen, ?_, ?_⟩
    · intro v raw a hkn hraw hav ht
      obtain ⟨hvLt, k, hkAt, _⟩ := env.known_kind hkn
      cases k with
      | Box r =>
        exact absurd (hav r hkAt) (env.dom.entry_init v r (env.boxDef_of_kind_box hvLt hkAt))
      | No | Const _ | Arith _ _ _ | Param =>
        have hnb : ∀ r, edit.analysis.kinds.val[v.val]? ≠ some (.Box r) := by
          intro r h; rw [hkAt] at h; cases h
        have hrawNot := env.shadow_not_in_entry hkn hnb hraw
        rw [slot_not_in_entry env.entry hrawNot, hofNone _ (by omega)] at ht; cases ht
    · intro v a hs vf lo hi hvf hrg
      by_cases hvMem : v ∈ env.entry
      · exact False.elim (ind.i64EntryNoRange env.entryBlkS v hhold0 hvMem vf lo hi hvf hrg)
      · rw [slot_not_in_entry env.entry hvMem, hofNone _ (by omega)] at hs; cases hs

theorem unboxIntsRegs_step_noop (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {b pos : Nat} {blk : ssa.SsaBlock} {ins : ssa.SsaInstr} {sRegs tRegs : RegFile}
    (hblk : edit.analysis.original.blocks.val[b]? = some blk)
    (hins : blk.instrs.val[pos]? = some ins)
    (hnoBox : ∀ d raw, ins ≠ .BoxI64 d raw)
    (hr : UnboxIntsRegs env b pos sRegs tRegs) :
    UnboxIntsRegs env b (pos + 1) sRegs tRegs := by
  refine ⟨env.dom.reach_step_instr b pos blk ins hblk hins hr.reach,
    hr.agree, hr.shadowInv, ?_, ?_⟩
  · intro v raw hkn hkBox hav
    obtain ⟨hvLt, _, _, _⟩ := env.known_kind hkn
    have hprev := (env.dom.step_nonbox_kill b pos blk ins v raw hblk hins hr.reach
      (env.boxDef_of_kind_box hvLt hkBox) (hnoBox v raw) hav).1
    exact hr.boxShadowInv v raw hkn hkBox hprev
  · intro ind hind
    have hsf := hr.staticFacts ind hind
    refine ⟨hsf.exec, ?_, hsf.i64RangeInv⟩
    intro v raw a hkn hraw hav ht
    refine hsf.rangeInv v raw a hkn hraw (fun r hkBox => ?_) ht
    obtain ⟨hvLt, _, _, _⟩ := env.known_kind hkn
    exact (env.dom.step_nonbox_kill b pos blk ins v r hblk hins hr.reach
      (env.boxDef_of_kind_box hvLt hkBox) (hnoBox v r) (hav r hkBox)).1

theorem unboxIntsRegs_write_plain (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {b pos : Nat} {blk : ssa.SsaBlock} {ins : ssa.SsaInstr} {sRegs tRegs : RegFile}
    {d : ssa.ValId} {val : FullVal}
    (hblk : edit.analysis.original.blocks.val[b]? = some blk)
    (hins : blk.instrs.val[pos]? = some ins)
    (hdIn : d ∈ verifierDestinations ins)
    (hnoBox : ∀ v raw, ins ≠ .BoxI64 v raw)
    (hdLt : d.val < edit.analysis.original.val_types.val.length)
    (hdNotKn : ¬ Known edit.analysis.live d)
    (hi64Val : ∀ ind, env.factsInd = some ind →
      ∀ a : Int64, val = .i64 a →
        ∀ vf lo hi, opt.facts.Facts.val facts fi d = ok vf →
          opt.facts.int_range vf = ok (some (lo, hi)) →
          lo.val ≤ a.toInt ∧ a.toInt ≤ hi.val)
    (hr : UnboxIntsRegs env b pos sRegs tRegs) :
    UnboxIntsRegs env b (pos + 1)
      (sRegs.write (CoreToFullSsa.slot env.entry d) val)
      (tRegs.write (CoreToFullSsa.slot env.entry d) val) := by
  have hslotNe : ∀ (v raw : ssa.ValId), Known edit.analysis.live v →
      (∀ r, edit.analysis.kinds.val[v.val]? ≠ some (.Box r)) →
      edit.shadow.val[v.val]? = some raw →
      CoreToFullSsa.slot env.entry raw ≠ CoreToFullSsa.slot env.entry d :=
    fun v raw hkn hnb hraw => env.shadow_slot_ne_orig hkn hnb hraw hdLt
  have hvNe : ∀ v, Known edit.analysis.live v →
      CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry d := by
    intro v hkn heq
    have hdEq : v = d := by
      have hvNot := env.known_not_in_entry hkn
      rw [slot_not_in_entry env.entry hvNot] at heq
      by_cases hdMem : d ∈ env.entry
      · have hslotD : CoreToFullSsa.slot env.entry d < env.entry.length := by
          unfold CoreToFullSsa.slot
          cases hfi : env.entry.idxOf? d with
          | none => exact absurd hdMem (List.idxOf?_eq_none_iff.mp hfi)
          | some idx => exact (List.idxOf?_eq_some_iff.mp hfi).1
        omega
      · rw [slot_not_in_entry env.entry hdMem] at heq
        exact UScalar.eq_of_val_eq (by omega)
    subst hdEq; exact hdNotKn hkn
  have huniq := hpwf.defsUnique _ edit.analysis.originalAt
  have hhold0 : edit.analysis.original.blocks.val[0]? = some env.entryBlkS := by
    simpa [List.head?_eq_getElem?] using env.entryS
  have hentryNodup : env.entry.Nodup :=
    (List.nodup_append.mp ((List.nodup_flatMap.mp huniq).1 env.entryBlkS (List.mem_of_getElem? hhold0))).1
  have hrawNeBox : ∀ v raw, Known edit.analysis.live v →
      edit.analysis.kinds.val[v.val]? = some (.Box raw) →
      env.dom.avail b (pos + 1) v →
      env.dom.avail b pos v ∧ CoreToFullSsa.slot env.entry raw ≠ CoreToFullSsa.slot env.entry d := by
    intro v raw hkn hkBox hav
    obtain ⟨hvLt, _, _, _⟩ := env.known_kind hkn
    have hbd := env.boxDef_of_kind_box hvLt hkBox
    obtain ⟨hprev, hrawNotIn⟩ := env.dom.step_nonbox_kill b pos blk ins v raw hblk hins hr.reach hbd (hnoBox v raw) hav
    refine ⟨hprev, fun heq => hrawNotIn ?_⟩
    have hslotInj := slot_inj hentryNodup heq
    exact hslotInj ▸ hdIn
  refine ⟨env.dom.reach_step_instr b pos blk ins hblk hins hr.reach, ?_, ?_, ?_, ?_⟩
  · intro s hs
    by_cases hsd : s = CoreToFullSsa.slot env.entry d
    · subst hsd; simp [RegFile.write]
    · simp [RegFile.write, Ne.symm hsd, hr.agree s hs]
  · intro v raw hkn hnb hraw
    have h1 := hslotNe v raw hkn hnb hraw
    have h2 := hvNe v hkn
    simp [RegFile.write, Ne.symm h1, Ne.symm h2]
    exact hr.shadowInv v raw hkn hnb hraw
  · intro v raw hkn hkBox hav
    obtain ⟨hprev, hrawNe⟩ := hrawNeBox v raw hkn hkBox hav
    have h2 := hvNe v hkn
    simp [RegFile.write, Ne.symm hrawNe, Ne.symm h2]
    exact hr.boxShadowInv v raw hkn hkBox hprev
  · intro ind hind
    have hsf := hr.staticFacts ind hind
    refine ⟨hsf.exec, ?_, ?_⟩
    · intro v raw a hkn hraw hav ht
      obtain ⟨hvLt, k, hkAt, _⟩ := env.known_kind hkn
      cases k with
      | Box r =>
        have hrEq : raw = r := Option.some.inj (hraw.symm.trans (env.shadow_of_known_box hkn hkAt))
        subst hrEq
        obtain ⟨hprev, hrawNe⟩ := hrawNeBox v raw hkn hkAt (hav raw hkAt)
        simp [RegFile.write, Ne.symm hrawNe] at ht
        exact hsf.rangeInv v raw a hkn hraw (fun r' hr' => by
          rw [hkAt] at hr'; cases hr'; exact hprev) ht
      | No | Const _ | Arith _ _ _ | Param =>
        have hnb : ∀ r, edit.analysis.kinds.val[v.val]? ≠ some (.Box r) := by
          intro r h; rw [hkAt] at h; cases h
        have h1 := hslotNe v raw hkn hnb hraw
        simp [RegFile.write, Ne.symm h1] at ht
        exact hsf.rangeInv v raw a hkn hraw (fun r hr' => absurd hr' (hnb r)) ht
    · intro v a hs vf lo hi hvf hrg
      by_cases hvd : v = d
      · subst hvd
        simp [RegFile.write] at hs
        exact hi64Val ind hind a hs vf lo hi hvf hrg
      · have hne : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry d :=
          fun h => hvd (slot_inj hentryNodup h)
        simp [RegFile.write, Ne.symm hne] at hs
        exact hsf.i64RangeInv v a hs vf lo hi hvf hrg

/-- Executing a pre-existing `.BoxI64 d raw` instruction (which may be `Known live d` with
`kinds[d] = some (.Box raw)`) preserves `UnboxIntsRegs`! -/
theorem unboxIntsRegs_write_box (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {b pos : Nat} {blk : ssa.SsaBlock} {sRegs tRegs : RegFile}
    {d raw : ssa.ValId} {a : Int64}
    (hblk : edit.analysis.original.blocks.val[b]? = some blk)
    (hins : blk.instrs.val[pos]? = some (.BoxI64 d raw))
    (hdLt : d.val < edit.analysis.original.val_types.val.length)
    (hreadRaw : tRegs (CoreToFullSsa.slot env.entry raw) = some (.i64 a))
    (hr : UnboxIntsRegs env b pos sRegs tRegs) :
    UnboxIntsRegs env b (pos + 1)
      (sRegs.write (CoreToFullSsa.slot env.entry d) (.int a.toInt))
      (tRegs.write (CoreToFullSsa.slot env.entry d) (.int a.toInt)) := by
  have huniq := hpwf.defsUnique _ edit.analysis.originalAt
  have hdefInB := hpwf.defsInBounds _ edit.analysis.originalAt
  have hhold0 : edit.analysis.original.blocks.val[0]? = some env.entryBlkS := by
    simpa [List.head?_eq_getElem?] using env.entryS
  have hentryNodup : env.entry.Nodup :=
    (List.nodup_append.mp ((List.nodup_flatMap.mp huniq).1 env.entryBlkS (List.mem_of_getElem? hhold0))).1
  have hdNeRaw : d ≠ raw := env.dom.box_not_self d raw ⟨b, pos, blk, hblk, hins⟩
  have hslotDNeRaw : CoreToFullSsa.slot env.entry raw ≠ CoreToFullSsa.slot env.entry d :=
    fun h => hdNeRaw (slot_inj hentryNodup h).symm
  have hdKindIfKn : Known edit.analysis.live d → edit.analysis.kinds.val[d.val]? = some (.Box raw) := by
    intro hkn
    obtain ⟨_, k, hkAt, hkNe⟩ := env.known_kind hkn
    obtain ⟨k', hk', hcl⟩ := env.hkindCl (UScalar.cast .Usize d) (by rw [cast_usize]; exact hdLt)
    rw [cast_usize] at hk'; cases Option.some.inj (hk'.symm.trans hkAt)
    have hdefSites := production_definitions huniq hdefInB edit.analysis.definitionSites
    have hbLt : b < edit.analysis.original.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
    have hpLt : pos < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
    have hblksB := hpwf.blocksBound _ edit.analysis.originalAt
    have hinsB := hpwf.instrsBound _ edit.analysis.originalAt blk (List.mem_of_getElem? hblk)
    have hbU : ∃ bU : U32, bU.val = b := ⟨UScalar.ofNatCore b (by scalar_tac), rfl⟩
    have hpU : ∃ pU : U32, pU.val = pos := ⟨UScalar.ofNatCore pos (by scalar_tac), rfl⟩
    obtain ⟨bU, hbUEq⟩ := hbU; obtain ⟨pU, hpUEq⟩ := hpU
    obtain ⟨v', hv', hval'⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
      (alloc.vec.Vec.push_spec (alloc.vec.Vec.new ssa.ValId) d (by simp [alloc.vec.Vec.new]; scalar_tac))
    have hdefsBox : opt.ir.instr_defs (.BoxI64 d raw) (alloc.vec.Vec.new ssa.ValId) = ok v' := by
      simpa [opt.ir.instr_defs] using hv'
    have hdefHere := hdefSites.instr (row := bU) (index := pU) (value := d) (by rwa [hbUEq]) (by rwa [hpUEq])
      hdefsBox (by rw [hval']; simp [alloc.vec.Vec.new])
    obtain ⟨_, hcls⟩ := classify_int_value_ne_no hcl hkNe
    cases k with
    | No => exact absurd rfl hkNe
    | Param =>
      obtain ⟨_, _, hdefAt, _⟩ := hcls; rw [cast_usize] at hdefAt
      cases Option.some.inj (hdefAt.symm.trans hdefHere)
    | Const _ =>
      obtain ⟨b', idx', blk', _, hdefAt, hblk', hins'⟩ := hcls; rw [cast_usize] at hdefAt
      cases Option.some.inj (hdefAt.symm.trans hdefHere)
      rw [hbUEq] at hblk'; cases Option.some.inj (hblk.symm.trans hblk')
      rw [hpUEq] at hins'; cases Option.some.inj (hins.symm.trans hins')
    | Arith op _ _ =>
      obtain ⟨b', idx', blk', _, hdefAt, hblk', hins', _⟩ := hcls; rw [cast_usize] at hdefAt
      cases Option.some.inj (hdefAt.symm.trans hdefHere)
      rw [hbUEq] at hblk'; cases Option.some.inj (hblk.symm.trans hblk')
      rw [hpUEq] at hins'
      have hbad := Option.some.inj (hins.symm.trans hins')
      unfold arithmeticRow at hbad; split at hbad <;> [cases hbad; (split at hbad <;> cases hbad)]
    | Box raw' =>
      obtain ⟨b', idx', blk', _, hdefAt, hblk', hins'⟩ := hcls; rw [cast_usize] at hdefAt
      cases Option.some.inj (hdefAt.symm.trans hdefHere)
      rw [hbUEq] at hblk'; cases Option.some.inj (hblk.symm.trans hblk')
      rw [hpUEq] at hins'; cases Option.some.inj (hins.symm.trans hins')
      exact hkAt
  refine ⟨env.dom.reach_step_instr b pos blk (.BoxI64 d raw) hblk hins hr.reach, ?_, ?_, ?_, ?_⟩
  · intro s hs
    by_cases hsd : s = CoreToFullSsa.slot env.entry d
    · subst hsd; simp [RegFile.write]
    · simp [RegFile.write, Ne.symm hsd, hr.agree s hs]
  · intro v rawV hkn hnb hrawV
    have hvNeD : v ≠ d := fun h => by subst h; exact hnb raw (hdKindIfKn hkn)
    have hslotVNeD : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry d :=
      fun h => hvNeD (slot_inj hentryNodup h)
    have hslotRNeD : CoreToFullSsa.slot env.entry rawV ≠ CoreToFullSsa.slot env.entry d :=
      env.shadow_slot_ne_orig hkn hnb hrawV hdLt
    simp [RegFile.write, Ne.symm hslotVNeD, Ne.symm hslotRNeD]
    exact hr.shadowInv v rawV hkn hnb hrawV
  · intro v rawV hkn hkBox hav
    by_cases hvd : v = d
    · subst hvd
      have hrEq : rawV = raw := by
        have h1 := hdKindIfKn hkn; rw [h1] at hkBox; cases hkBox; rfl
      subst hrEq
      simp only [RegFile.write, ite_true, ite_eq_right (Ne.symm hslotDNeRaw), hreadRaw]
      exact Or.inr ⟨a, rfl, rfl⟩
    · have hslotVNeD : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry d :=
        fun h => hvd (slot_inj hentryNodup h)
      obtain ⟨hvLt, _, _, _⟩ := env.known_kind hkn
      have hbd := env.boxDef_of_kind_box hvLt hkBox
      have hneIns : ssa.SsaInstr.BoxI64 d raw ≠ .BoxI64 v rawV := fun h => hvd (by cases h; rfl)
      obtain ⟨hprev, hrawNotIn⟩ := env.dom.step_nonbox_kill b pos blk (.BoxI64 d raw) v rawV hblk hins hr.reach hbd hneIns hav
      have hrawNeD : rawV ≠ d := fun h => hrawNotIn (by subst h; simp [verifierDestinations])
      have hslotRNeD : CoreToFullSsa.slot env.entry rawV ≠ CoreToFullSsa.slot env.entry d :=
        fun h => hrawNeD (slot_inj hentryNodup h)
      simp [RegFile.write, Ne.symm hslotVNeD, Ne.symm hslotRNeD]
      exact hr.boxShadowInv v rawV hkn hkBox hprev
  · intro ind hind
    have hsf := hr.staticFacts ind hind
    refine ⟨hsf.exec, ?_, ?_⟩
    · intro v rawV a' hkn hrawV hav ht
      obtain ⟨hvLt, k, hkAt, _⟩ := env.known_kind hkn
      cases k with
      | Box r =>
        have hrEq : rawV = r := Option.some.inj (hrawV.symm.trans (env.shadow_of_known_box hkn hkAt))
        subst hrEq
        by_cases hvd : v = d
        · subst hvd
          have hrEq2 : rawV = raw := by
            have h1 := hdKindIfKn hkn; rw [h1] at hkAt; cases hkAt; rfl
          subst hrEq2
          intro vf lo hi hvf hrg
          rcases ind.boxRange b blk hblk hsf.exec v rawV
            (List.mem_of_getElem? hins) vf lo hi hvf hrg with hwide | ⟨vfR, loR, hiR, hvfR, hrgR, hloLe, hhiLe⟩
          · have hloA : Int64.minValue.toInt ≤ a'.toInt := by
              have h1 := BitVec.le_toInt (x := a'.toBitVec)
              have h2 : Int64.minValue.toInt = -(2 ^ 63 : Int) := by decide
              have h3 : a'.toInt = a'.toBitVec.toInt := rfl
              omega
            have hhiA : a'.toInt ≤ Int64.maxValue.toInt := by
              have h1 := BitVec.toInt_lt (x := a'.toBitVec)
              have h2 : Int64.maxValue.toInt = 2 ^ 63 - 1 := by decide
              have h3 : a'.toInt = a'.toBitVec.toInt := rfl
              omega
            exact ⟨le_trans hwide.1 hloA, le_trans hhiA hwide.2⟩
          · simp [RegFile.write, Ne.symm hslotDNeRaw] at ht
            have hrawLt : rawV.val < edit.analysis.original.val_types.val.length :=
              (hpwf.usesInBounds _ edit.analysis.originalAt blk (List.mem_of_getElem? hblk)).1
                (.BoxI64 v rawV) (List.mem_of_getElem? hins) rawV (by simp [allInstrOperands])
            have hsRaw : sRegs (CoreToFullSsa.slot env.entry rawV) = some (.i64 a') :=
              (hr.agree _ (env.slot_lt_orig_bound hrawLt)).trans ht
            have ⟨h1, h2⟩ := hsf.i64RangeInv rawV a' hsRaw vfR loR hiR hvfR hrgR
            exact ⟨le_trans hloLe h1, le_trans h2 hhiLe⟩
        · have hbd := env.boxDef_of_kind_box hvLt hkAt
          have hneIns : ssa.SsaInstr.BoxI64 d raw ≠ .BoxI64 v rawV := fun h => hvd (by cases h; rfl)
          obtain ⟨hprev, hrawNotIn⟩ := env.dom.step_nonbox_kill b pos blk (.BoxI64 d raw) v rawV hblk hins hr.reach hbd hneIns (hav rawV hkAt)
          have hrawNeD : rawV ≠ d := fun h => hrawNotIn (by subst h; simp [verifierDestinations])
          have hslotRNeD : CoreToFullSsa.slot env.entry rawV ≠ CoreToFullSsa.slot env.entry d :=
            fun h => hrawNeD (slot_inj hentryNodup h)
          simp [RegFile.write, Ne.symm hslotRNeD] at ht
          exact hsf.rangeInv v rawV a' hkn hrawV (fun r' hr' => by rw [hkAt] at hr'; cases hr'; exact hprev) ht
      | No | Const _ | Arith _ _ _ | Param =>
        have hnb : ∀ r, edit.analysis.kinds.val[v.val]? ≠ some (.Box r) := by
          intro r h; rw [hkAt] at h; cases h
        have hslotRNeD := env.shadow_slot_ne_orig hkn hnb hrawV hdLt
        simp [RegFile.write, Ne.symm hslotRNeD] at ht
        exact hsf.rangeInv v rawV a' hkn hrawV (fun r hr' => absurd hr' (hnb r)) ht
    · intro v a' hs vf lo hi hvf hrg
      by_cases hvd : v = d
      · subst hvd; simp [RegFile.write] at hs
      · have hne : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry d :=
          fun h => hvd (slot_inj hentryNodup h)
        simp [RegFile.write, Ne.symm hne] at hs
        exact hsf.i64RangeInv v a' hs vf lo hi hvf hrg

/-- Combined `.ConstSmall dst c` + `.ConstSmall raw c` register preservation! -/
theorem unboxIntsRegs_const_pair (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {b pos : Nat} {blk : ssa.SsaBlock} {sRegs tRegs : RegFile}
    {dst raw : ssa.ValId} {c : I64}
    (hblk : edit.analysis.original.blocks.val[b]? = some blk)
    (hins : blk.instrs.val[pos]? = some (.ConstSmall dst c))
    (hdLt : dst.val < edit.analysis.original.val_types.val.length)
    (hknD : Known edit.analysis.live dst)
    (hkD : edit.analysis.kinds.val[dst.val]? = some (.Const c))
    (hrawD : edit.shadow.val[dst.val]? = some raw)
    (hr : UnboxIntsRegs env b pos sRegs tRegs) :
    UnboxIntsRegs env b (pos + 1)
      (sRegs.write (CoreToFullSsa.slot env.entry dst) (.int c.val))
      ((tRegs.write (CoreToFullSsa.slot env.entry dst) (.int c.val)).write
        (CoreToFullSsa.slot env.entry raw) (.i64 (Int64.ofInt c.val))) := by
  have hnbD : ∀ r, edit.analysis.kinds.val[dst.val]? ≠ some (.Box r) := by
    intro r h; rw [hkD] at h; cases h
  have huniq := hpwf.defsUnique _ edit.analysis.originalAt
  have hhold0 : edit.analysis.original.blocks.val[0]? = some env.entryBlkS := by
    simpa [List.head?_eq_getElem?] using env.entryS
  have hentryNodup : env.entry.Nodup :=
    (List.nodup_append.mp ((List.nodup_flatMap.mp huniq).1 env.entryBlkS (List.mem_of_getElem? hhold0))).1
  have hrawNeOrig : ∀ s < env.entry.length + edit.analysis.original.val_types.val.length,
      s ≠ CoreToFullSsa.slot env.entry raw := by
    intro s hs heq
    obtain ⟨r', hr', hge, _, _⟩ := env.shadow_of_known_fresh hknD hnbD
    cases Option.some.inj (hrawD.symm.trans hr')
    rw [slot_not_in_entry env.entry (env.shadow_not_in_entry hknD hnbD hrawD)] at heq
    omega
  have hcBounds : -(2 ^ 63 : Int) ≤ c.val ∧ c.val < 2 ^ 63 := by
    have hb := c.hBounds
    exact ⟨hb.1, hb.2⟩
  have hciToInt : (Int64.ofInt c.val).toInt = c.val :=
    Int64.toInt_ofInt_of_le hcBounds.1 hcBounds.2
  refine ⟨env.dom.reach_step_instr b pos blk (.ConstSmall dst c) hblk hins hr.reach, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hsr : s ≠ CoreToFullSsa.slot env.entry raw := hrawNeOrig s hs
    by_cases hsd : s = CoreToFullSsa.slot env.entry dst
    · subst hsd; simp [RegFile.write, Ne.symm hsr]
    · simp [RegFile.write, Ne.symm hsr, Ne.symm hsd, hr.agree s hs]
  · intro v rawV hknV hnbV hrawV
    by_cases hvd : v = dst
    · subst hvd
      cases Option.some.inj (hrawD.symm.trans hrawV)
      simp only [RegFile.write, ite_true]
      exact Or.inr ⟨Int64.ofInt c.val, rfl, by rw [hciToInt]⟩
    · have hvNeD : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry dst :=
        fun h => hvd (slot_inj hentryNodup h)
      have hrawVNeD : CoreToFullSsa.slot env.entry rawV ≠ CoreToFullSsa.slot env.entry dst :=
        env.shadow_slot_ne_orig hknV hnbV hrawV hdLt
      have hrawVNeRaw : CoreToFullSsa.slot env.entry rawV ≠ CoreToFullSsa.slot env.entry raw :=
        fun h => hvd (env.shadow_slot_inj hknV hknD hnbV hnbD hrawV hrawD h)
      simp [RegFile.write, Ne.symm hvNeD, Ne.symm hrawVNeD, Ne.symm hrawVNeRaw]
      exact hr.shadowInv v rawV hknV hnbV hrawV
  · intro v rawV hknV hkBox hav
    obtain ⟨hvLt, _, _, _⟩ := env.known_kind hknV
    have hbd := env.boxDef_of_kind_box hvLt hkBox
    have hneIns : ssa.SsaInstr.ConstSmall dst c ≠ .BoxI64 v rawV := fun h => by cases h
    obtain ⟨hprev, hrawNotIn⟩ := env.dom.step_nonbox_kill b pos blk (.ConstSmall dst c) v rawV hblk hins hr.reach hbd hneIns hav
    have hvNeD : v ≠ dst := fun h => by subst h; rw [hkD] at hkBox; cases hkBox
    have hslotVNeD : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry dst :=
      fun h => hvNeD (slot_inj hentryNodup h)
    have hrawNeD : rawV ≠ dst := fun h => hrawNotIn (by subst h; simp [verifierDestinations])
    have hslotRNeD : CoreToFullSsa.slot env.entry rawV ≠ CoreToFullSsa.slot env.entry dst :=
      fun h => hrawNeD (slot_inj hentryNodup h)
    have hrawVLt : rawV.val < edit.analysis.original.val_types.val.length := by
      rcases hbd with ⟨bv, pv, blkv, hblkv, hinsv⟩
      exact (hpwf.usesInBounds _ edit.analysis.originalAt blkv (List.mem_of_getElem? hblkv)).1
        (.BoxI64 v rawV) (List.mem_of_getElem? hinsv) rawV (by simp [allInstrOperands])
    have hslotRNeRaw : CoreToFullSsa.slot env.entry rawV ≠ CoreToFullSsa.slot env.entry raw :=
      hrawNeOrig _ (env.slot_lt_orig_bound hrawVLt)
    simp [RegFile.write, Ne.symm hslotVNeD, Ne.symm hslotRNeD, Ne.symm hslotRNeRaw]
    exact hr.boxShadowInv v rawV hknV hkBox hprev
  · intro ind hind
    have hsf := hr.staticFacts ind hind
    refine ⟨hsf.exec, ?_, ?_⟩
    · intro v rawV a hknV hrawV hav ht
      obtain ⟨hvLt, k, hkAt, _⟩ := env.known_kind hknV
      cases k with
      | Box r =>
        have hrEq : rawV = r := Option.some.inj (hrawV.symm.trans (env.shadow_of_known_box hknV hkAt))
        subst hrEq
        have hbd := env.boxDef_of_kind_box hvLt hkAt
        have hneIns : ssa.SsaInstr.ConstSmall dst c ≠ .BoxI64 v rawV := fun h => by cases h
        obtain ⟨hprev, hrawNotIn⟩ := env.dom.step_nonbox_kill b pos blk (.ConstSmall dst c) v rawV hblk hins hr.reach hbd hneIns (hav rawV hkAt)
        have hrawNeD : rawV ≠ dst := fun h => hrawNotIn (by subst h; simp [verifierDestinations])
        have hslotRNeD : CoreToFullSsa.slot env.entry rawV ≠ CoreToFullSsa.slot env.entry dst :=
          fun h => hrawNeD (slot_inj hentryNodup h)
        have hrawVLt : rawV.val < edit.analysis.original.val_types.val.length := by
          rcases hbd with ⟨bv, pv, blkv, hblkv, hinsv⟩
          exact (hpwf.usesInBounds _ edit.analysis.originalAt blkv (List.mem_of_getElem? hblkv)).1
            (.BoxI64 v rawV) (List.mem_of_getElem? hinsv) rawV (by simp [allInstrOperands])
        have hslotRNeRaw : CoreToFullSsa.slot env.entry rawV ≠ CoreToFullSsa.slot env.entry raw :=
          hrawNeOrig _ (env.slot_lt_orig_bound hrawVLt)
        simp [RegFile.write, Ne.symm hslotRNeD, Ne.symm hslotRNeRaw] at ht
        exact hsf.rangeInv v rawV a hknV hrawV (fun r' hr' => by rw [hkAt] at hr'; cases hr'; exact hprev) ht
      | No | Const _ | Arith _ _ _ | Param =>
        have hnbV : ∀ r, edit.analysis.kinds.val[v.val]? ≠ some (.Box r) := by
          intro r h; rw [hkAt] at h; cases h
        by_cases hvd : v = dst
        · subst hvd
          cases Option.some.inj (hrawD.symm.trans hrawV)
          simp [RegFile.write] at ht; subst ht
          rw [hciToInt]
          exact ind.constRange b blk hblk hsf.exec v c (List.mem_of_getElem? hins)
        · have hrawVNeD : CoreToFullSsa.slot env.entry rawV ≠ CoreToFullSsa.slot env.entry dst :=
            env.shadow_slot_ne_orig hknV hnbV hrawV hdLt
          have hrawVNeRaw : CoreToFullSsa.slot env.entry rawV ≠ CoreToFullSsa.slot env.entry raw :=
            fun h => hvd (env.shadow_slot_inj hknV hknD hnbV hnbD hrawV hrawD h)
          simp [RegFile.write, Ne.symm hrawVNeD, Ne.symm hrawVNeRaw] at ht
          exact hsf.rangeInv v rawV a hknV hrawV (fun r hr' => absurd hr' (hnbV r)) ht
    · intro v a hs vf lo hi hvf hrg
      by_cases hvd : v = dst
      · subst hvd; simp [RegFile.write] at hs
      · have hne : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry dst :=
          fun h => hvd (slot_inj hentryNodup h)
        simp [RegFile.write, Ne.symm hne] at hs
        exact hsf.i64RangeInv v a hs vf lo hi hvf hrg

/-- Combined `arithmeticRow op raw sl sr` + `.BoxI64 dst raw` register preservation! -/
theorem unboxIntsRegs_arith_pair (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {b pos : Nat} {blk : ssa.SsaBlock} {sRegs tRegs : RegFile}
    {op : U8} {dst l r raw : ssa.ValId} {a bVal : Int64}
    (hblk : edit.analysis.original.blocks.val[b]? = some blk)
    (hins : blk.instrs.val[pos]? = some (arithmeticRow op dst l r))
    (hdLt : dst.val < edit.analysis.original.val_types.val.length)
    (hknD : Known edit.analysis.live dst)
    (hkD : edit.analysis.kinds.val[dst.val]? = some (.Arith op l r))
    (hrawD : edit.shadow.val[dst.val]? = some raw)
    (af : ArithmeticFacts facts fi op l r)
    (hlLo : af.leftRange.1.val ≤ a.toInt) (hlHi : a.toInt ≤ af.leftRange.2.val)
    (hrLo : af.rightRange.1.val ≤ bVal.toInt) (hrHi : bVal.toInt ≤ af.rightRange.2.val)
    (hr : UnboxIntsRegs env b pos sRegs tRegs) :
    let resInt := (SpecLoop.arithmeticOp op).eval a.toInt bVal.toInt
    UnboxIntsRegs env b (pos + 1)
      (sRegs.write (CoreToFullSsa.slot env.entry dst) (.int resInt))
      ((tRegs.write (CoreToFullSsa.slot env.entry raw) (.i64 (Int64.ofInt resInt))).write
        (CoreToFullSsa.slot env.entry dst) (.int resInt)) := by
  intro resInt
  have hnbD : ∀ x, edit.analysis.kinds.val[dst.val]? ≠ some (.Box x) := by
    intro x h; rw [hkD] at h; cases h
  have huniq := hpwf.defsUnique _ edit.analysis.originalAt
  have hhold0 : edit.analysis.original.blocks.val[0]? = some env.entryBlkS := by
    simpa [List.head?_eq_getElem?] using env.entryS
  have hentryNodup : env.entry.Nodup :=
    (List.nodup_append.mp ((List.nodup_flatMap.mp huniq).1 env.entryBlkS (List.mem_of_getElem? hhold0))).1
  have hrawNeOrig : ∀ s < env.entry.length + edit.analysis.original.val_types.val.length,
      s ≠ CoreToFullSsa.slot env.entry raw := by
    intro s hs heq
    obtain ⟨r', hr', hge, _, _⟩ := env.shadow_of_known_fresh hknD hnbD
    cases Option.some.inj (hrawD.symm.trans hr')
    rw [slot_not_in_entry env.entry (env.shadow_not_in_entry hknD hnbD hrawD)] at heq
    omega
  have hbounds := af.bounds hlLo hlHi hrLo hrHi
  have hstrict : -(2 ^ 63 : Int) ≤ resInt ∧ resInt < 2 ^ 63 := by
    rw [Int64.toInt_minValue, Int64.toInt_maxValue] at hbounds
    change -(2 ^ 63 : Int) ≤ resInt ∧ resInt ≤ 2 ^ 63 - 1 at hbounds; omega
  have hresToInt : (Int64.ofInt resInt).toInt = resInt :=
    Int64.toInt_ofInt_of_le hstrict.1 hstrict.2
  have hresRange : af.resultRange.1.val ≤ resInt ∧ resInt ≤ af.resultRange.2.val := by
    have hsound := BeamcCore.Opt.FactsProofs.arith_interval_sound op af.leftRange.1 af.leftRange.2
      af.rightRange.1 af.rightRange.2
    rw [Prod.eta, Prod.eta, af.resultInterval] at hsound
    have h1 := (WP.spec_ok _).mp hsound af.resultRange.1 af.resultRange.2 rfl
      a.toInt bVal.toInt hlLo hlHi hrLo hrHi
    simpa [resInt, int_operation] using h1
  have harithDest : verifierDestinations (arithmeticRow op dst l r) = [dst] := by
    unfold arithmeticRow; split <;> [rfl; (split <;> rfl)]
  have hneBoxIns : ∀ v rawV, arithmeticRow op dst l r ≠ .BoxI64 v rawV := by
    intro v rawV h; unfold arithmeticRow at h; split at h <;> [cases h; (split at h <;> cases h)]
  refine ⟨env.dom.reach_step_instr b pos blk (arithmeticRow op dst l r) hblk hins hr.reach, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hsr : s ≠ CoreToFullSsa.slot env.entry raw := hrawNeOrig s hs
    by_cases hsd : s = CoreToFullSsa.slot env.entry dst
    · subst hsd; simp [RegFile.write]
    · simp [RegFile.write, Ne.symm hsr, Ne.symm hsd, hr.agree s hs]
  · intro v rawV hknV hnbV hrawV
    by_cases hvd : v = dst
    · subst hvd
      cases Option.some.inj (hrawD.symm.trans hrawV)
      have hsrD : CoreToFullSsa.slot env.entry raw ≠ CoreToFullSsa.slot env.entry v :=
        env.shadow_slot_ne_orig hknD hnbD hrawD hdLt
      simp only [RegFile.write, ite_true, ite_eq_right (Ne.symm hsrD)]
      exact Or.inr ⟨Int64.ofInt resInt, rfl, by rw [hresToInt]⟩
    · have hvNeD : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry dst :=
        fun h => hvd (slot_inj hentryNodup h)
      have hrawVNeD : CoreToFullSsa.slot env.entry rawV ≠ CoreToFullSsa.slot env.entry dst :=
        env.shadow_slot_ne_orig hknV hnbV hrawV hdLt
      have hrawVNeRaw : CoreToFullSsa.slot env.entry rawV ≠ CoreToFullSsa.slot env.entry raw :=
        fun h => hvd (env.shadow_slot_inj hknV hknD hnbV hnbD hrawV hrawD h)
      simp [RegFile.write, Ne.symm hvNeD, Ne.symm hrawVNeD, Ne.symm hrawVNeRaw]
      exact hr.shadowInv v rawV hknV hnbV hrawV
  · intro v rawV hknV hkBox hav
    obtain ⟨hvLt, _, _, _⟩ := env.known_kind hknV
    have hbd := env.boxDef_of_kind_box hvLt hkBox
    obtain ⟨hprev, hrawNotIn⟩ := env.dom.step_nonbox_kill b pos blk (arithmeticRow op dst l r) v rawV
      hblk hins hr.reach hbd (hneBoxIns v rawV) hav
    have hvNeD : v ≠ dst := fun h => by subst h; rw [hkD] at hkBox; cases hkBox
    have hslotVNeD : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry dst :=
      fun h => hvNeD (slot_inj hentryNodup h)
    have hrawNeD : rawV ≠ dst := fun h => hrawNotIn (by subst h; rw [harithDest]; simp)
    have hslotRNeD : CoreToFullSsa.slot env.entry rawV ≠ CoreToFullSsa.slot env.entry dst :=
      fun h => hrawNeD (slot_inj hentryNodup h)
    have hrawVLt : rawV.val < edit.analysis.original.val_types.val.length := by
      rcases hbd with ⟨bv, pv, blkv, hblkv, hinsv⟩
      exact (hpwf.usesInBounds _ edit.analysis.originalAt blkv (List.mem_of_getElem? hblkv)).1
        (.BoxI64 v rawV) (List.mem_of_getElem? hinsv) rawV (by simp [allInstrOperands])
    have hslotRNeRaw : CoreToFullSsa.slot env.entry rawV ≠ CoreToFullSsa.slot env.entry raw :=
      hrawNeOrig _ (env.slot_lt_orig_bound hrawVLt)
    simp [RegFile.write, Ne.symm hslotVNeD, Ne.symm hslotRNeD, Ne.symm hslotRNeRaw]
    exact hr.boxShadowInv v rawV hknV hkBox hprev
  · intro ind hind
    have hsf := hr.staticFacts ind hind
    refine ⟨hsf.exec, ?_, ?_⟩
    · intro v rawV a' hknV hrawV hav ht
      obtain ⟨hvLt, k, hkAt, _⟩ := env.known_kind hknV
      cases k with
      | Box r' =>
        have hrEq : rawV = r' := Option.some.inj (hrawV.symm.trans (env.shadow_of_known_box hknV hkAt))
        subst hrEq
        have hbd := env.boxDef_of_kind_box hvLt hkAt
        obtain ⟨hprev, hrawNotIn⟩ := env.dom.step_nonbox_kill b pos blk (arithmeticRow op dst l r) v rawV
          hblk hins hr.reach hbd (hneBoxIns v rawV) (hav rawV hkAt)
        have hrawNeD : rawV ≠ dst := fun h => hrawNotIn (by subst h; rw [harithDest]; simp)
        have hslotRNeD : CoreToFullSsa.slot env.entry rawV ≠ CoreToFullSsa.slot env.entry dst :=
          fun h => hrawNeD (slot_inj hentryNodup h)
        have hrawVLt : rawV.val < edit.analysis.original.val_types.val.length := by
          rcases hbd with ⟨bv, pv, blkv, hblkv, hinsv⟩
          exact (hpwf.usesInBounds _ edit.analysis.originalAt blkv (List.mem_of_getElem? hblkv)).1
            (.BoxI64 v rawV) (List.mem_of_getElem? hinsv) rawV (by simp [allInstrOperands])
        have hslotRNeRaw : CoreToFullSsa.slot env.entry rawV ≠ CoreToFullSsa.slot env.entry raw :=
          hrawNeOrig _ (env.slot_lt_orig_bound hrawVLt)
        simp [RegFile.write, Ne.symm hslotRNeD, Ne.symm hslotRNeRaw] at ht
        exact hsf.rangeInv v rawV a' hknV hrawV (fun r'' hr'' => by rw [hkAt] at hr''; cases hr''; exact hprev) ht
      | No | Const _ | Arith _ _ _ | Param =>
        have hnbV : ∀ x, edit.analysis.kinds.val[v.val]? ≠ some (.Box x) := by
          intro x h; rw [hkAt] at h; cases h
        by_cases hvd : v = dst
        · subst hvd
          cases Option.some.inj (hrawD.symm.trans hrawV)
          have hsrD : CoreToFullSsa.slot env.entry raw ≠ CoreToFullSsa.slot env.entry v :=
            env.shadow_slot_ne_orig hknD hnbD hrawD hdLt
          simp [RegFile.write, Ne.symm hsrD] at ht; subst ht
          rw [hresToInt]
          intro vf lo hi hvf hrg
          have hsub := ind.arithRange b blk hblk hsf.exec op v l r
            (List.mem_of_getElem? hins) af vf lo hi hvf hrg
          exact ⟨le_trans hsub.1 hresRange.1, le_trans hresRange.2 hsub.2⟩
        · have hrawVNeD : CoreToFullSsa.slot env.entry rawV ≠ CoreToFullSsa.slot env.entry dst :=
            env.shadow_slot_ne_orig hknV hnbV hrawV hdLt
          have hrawVNeRaw : CoreToFullSsa.slot env.entry rawV ≠ CoreToFullSsa.slot env.entry raw :=
            fun h => hvd (env.shadow_slot_inj hknV hknD hnbV hnbD hrawV hrawD h)
          simp [RegFile.write, Ne.symm hrawVNeD, Ne.symm hrawVNeRaw] at ht
          exact hsf.rangeInv v rawV a' hknV hrawV (fun r' hr' => absurd hr' (hnbV r')) ht
    · intro v a' hs vf lo hi hvf hrg
      by_cases hvd : v = dst
      · subst hvd; simp [RegFile.write] at hs
      · have hne : CoreToFullSsa.slot env.entry v ≠ CoreToFullSsa.slot env.entry dst :=
          fun h => hvd (slot_inj hentryNodup h)
        simp [RegFile.write, Ne.symm hne] at hs
        exact hsf.i64RangeInv v a' hs vf lo hi hvf hrg

/-! ### 3. Frame, continuation, and state relations for `unbox_ints` -/

/-- Register relation during the block-entry `.BoxI64` prologue:
`boxes[0..j-1]` have already boxed `tRegs[shadow[p]]` into `tRegs[p]`, while `boxes[j..]`
still need to execute (so `sRegs` and `tRegs` agree everywhere EXCEPT possibly on the pending
`boxes[j..]` destinations, and for every pending `.BoxI64 p raw` in `boxes[j..]`,
`tRegs[raw] = some (.i64 a)` implies `sRegs[p] = some (.int a.toInt)`). -/
structure UnboxIntsPrologueRegs (env : UnboxIntsEnv edit hpwf hsrc htgt)
    (b : Nat) (boxes : List ssa.SsaInstr) (j : Nat) (sRegs tRegs : RegFile) : Prop where
  reach : env.dom.reach b 0
  jLe : j ≤ boxes.length
  agreeNonPending : ∀ s < env.entry.length + edit.analysis.original.val_types.val.length,
    (∀ k p raw, j ≤ k → boxes[k]? = some (.BoxI64 p raw) → s ≠ CoreToFullSsa.slot env.entry p) →
    sRegs s = tRegs s
  pendingReady : ∀ k p raw, j ≤ k → boxes[k]? = some (.BoxI64 p raw) →
    ∀ a : Int64, tRegs (CoreToFullSsa.slot env.entry raw) = some (.i64 a) →
      sRegs (CoreToFullSsa.slot env.entry p) = some (.int a.toInt)
  shadowInv : ∀ (v raw : ssa.ValId),
    Known edit.analysis.live v →
    (∀ r, edit.analysis.kinds.val[v.val]? ≠ some (.Box r)) →
    edit.shadow.val[v.val]? = some raw →
    tRegs (CoreToFullSsa.slot env.entry raw) = none ∨
      ∃ a : Int64, tRegs (CoreToFullSsa.slot env.entry raw) = some (.i64 a) ∧
        sRegs (CoreToFullSsa.slot env.entry v) = some (.int a.toInt)
  boxShadowInv : ∀ (v raw : ssa.ValId),
    Known edit.analysis.live v →
    edit.analysis.kinds.val[v.val]? = some (.Box raw) →
    env.dom.avail b 0 v →
    tRegs (CoreToFullSsa.slot env.entry raw) = none ∨
      ∃ a : Int64, tRegs (CoreToFullSsa.slot env.entry raw) = some (.i64 a) ∧
        sRegs (CoreToFullSsa.slot env.entry v) = some (.int a.toInt)
  staticFacts : ∀ ind, env.factsInd = some ind →
    UnboxIntsStaticFacts env ind b 0 sRegs tRegs

theorem unboxIntsPrologue_done (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {b : Nat} {boxes : List ssa.SsaInstr} {sRegs tRegs : RegFile}
    (hp : UnboxIntsPrologueRegs env b boxes boxes.length sRegs tRegs) :
    UnboxIntsRegs env b 0 sRegs tRegs :=
  ⟨hp.reach,
   fun s hs => hp.agreeNonPending s hs (fun k _ _ hk hget => by
    have := (List.getElem?_eq_some_iff.mp hget).1; omega),
   hp.shadowInv, hp.boxShadowInv, hp.staticFacts⟩

theorem unboxIntsPrologue_step (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {b j : Nat} {oldBlk midBlk : ssa.SsaBlock} {sRegs tRegs : RegFile}
    {p raw : ssa.ValId} {a : Int64}
    (hblk : edit.analysis.original.blocks.val[b]? = some oldBlk)
    (hbm : IntBlockMap edit.analysis.original.val_types.val.length
      edit.analysis.kinds edit.analysis.live edit.shadow oldBlk midBlk)
    (hjLt : j < hbm.boxes.length)
    (hgetJ : hbm.boxes[j]? = some (.BoxI64 p raw))
    (_hreadRaw : tRegs (CoreToFullSsa.slot env.entry raw) = some (.i64 a))
    (hsAtP : sRegs (CoreToFullSsa.slot env.entry p) = some (.int a.toInt))
    (hp : UnboxIntsPrologueRegs env b hbm.boxes j sRegs tRegs) :
    UnboxIntsPrologueRegs env b hbm.boxes (j + 1) sRegs
      (tRegs.write (CoreToFullSsa.slot env.entry p) (.int a.toInt)) := by
  have huniq := hpwf.defsUnique _ edit.analysis.originalAt
  have hhold0 : edit.analysis.original.blocks.val[0]? = some env.entryBlkS := by
    simpa [List.head?_eq_getElem?] using env.entryS
  have hentryNodup : env.entry.Nodup :=
    (List.nodup_append.mp ((List.nodup_flatMap.mp huniq).1 env.entryBlkS (List.mem_of_getElem? hhold0))).1
  have hparamsNodup : oldBlk.params.val.Nodup :=
    (List.nodup_append.mp ((List.nodup_flatMap.mp huniq).1 oldBlk (List.mem_of_getElem? hblk))).1
  obtain ⟨p', raw', heqB, hpMem, hpLt, hknP, hkP, hrawP⟩ :=
    hbm.paramEmit.boxes_origin (List.mem_of_getElem? hgetJ)
  cases heqB
  have hslotPNeShadow : ∀ (v rV : ssa.ValId), Known edit.analysis.live v →
      (∀ r, edit.analysis.kinds.val[v.val]? ≠ some (.Box r)) →
      edit.shadow.val[v.val]? = some rV →
      CoreToFullSsa.slot env.entry rV ≠ CoreToFullSsa.slot env.entry p :=
    fun v rV hknV hnbV hrawV => env.shadow_slot_ne_orig hknV hnbV hrawV hpLt
  have hboxRawNeP : ∀ (v rV : ssa.ValId), Known edit.analysis.live v →
      edit.analysis.kinds.val[v.val]? = some (.Box rV) →
      env.dom.avail b 0 v →
      CoreToFullSsa.slot env.entry rV ≠ CoreToFullSsa.slot env.entry p := by
    intro v rV hknV hkBox hav heq
    have hrEqP : rV = p := slot_inj hentryNodup heq
    subst hrEqP
    obtain ⟨hvLt, _, _, _⟩ := env.known_kind hknV
    exact env.dom.box_raw_not_param_at_avail b oldBlk v rV hblk hp.reach (env.boxDef_of_kind_box hvLt hkBox) hav hpMem
  refine ⟨hp.reach, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs hnotPend
    by_cases hsp : s = CoreToFullSsa.slot env.entry p
    · subst hsp; simp [RegFile.write, hsAtP]
    · simp [RegFile.write, Ne.symm hsp]
      refine hp.agreeNonPending s hs (fun k p2 r2 hk hgetK => ?_)
      by_cases hkj : k = j
      · subst hkj; rw [hgetJ] at hgetK; cases hgetK; exact hsp
      · exact hnotPend k p2 r2 (by omega) hgetK
  · intro k p2 r2 hk hgetK a2 ht2
    obtain ⟨_, _, heq2, _, _, hkn2, hk2, hraw2⟩ :=
      hbm.paramEmit.boxes_origin (List.mem_of_getElem? hgetK)
    cases heq2
    have hnb2 : ∀ r, edit.analysis.kinds.val[p2.val]? ≠ some (.Box r) := by
      intro r h; rw [hk2] at h; cases h
    have hne : CoreToFullSsa.slot env.entry r2 ≠ CoreToFullSsa.slot env.entry p :=
      hslotPNeShadow p2 r2 hkn2 hnb2 hraw2
    simp only [RegFile.write, ite_eq_right (Ne.symm hne)] at ht2
    exact hp.pendingReady k p2 r2 (by omega) hgetK a2 ht2
  · intro v rV hknV hnbV hrawV
    have hne := hslotPNeShadow v rV hknV hnbV hrawV
    simp [RegFile.write, Ne.symm hne]
    exact hp.shadowInv v rV hknV hnbV hrawV
  · intro v rV hknV hkBox hav
    have hne := hboxRawNeP v rV hknV hkBox hav
    simp [RegFile.write, Ne.symm hne]
    exact hp.boxShadowInv v rV hknV hkBox hav
  · intro ind hind
    have hsf := hp.staticFacts ind hind
    refine ⟨hsf.exec, ?_, hsf.i64RangeInv⟩
    intro v rV a' hknV hrawV hav ht
    obtain ⟨hvLt, k, hkAt, _⟩ := env.known_kind hknV
    cases k with
    | Box r =>
      have hrEq : rV = r := Option.some.inj (hrawV.symm.trans (env.shadow_of_known_box hknV hkAt))
      subst hrEq
      have hne := hboxRawNeP v rV hknV hkAt (hav rV hkAt)
      simp [RegFile.write, Ne.symm hne] at ht
      exact hsf.rangeInv v rV a' hknV hrawV hav ht
    | No | Const _ | Arith _ _ _ | Param =>
      have hnbV : ∀ r, edit.analysis.kinds.val[v.val]? ≠ some (.Box r) := by
        intro r h; rw [hkAt] at h; cases h
      have hne := hslotPNeShadow v rV hknV hnbV hrawV
      simp [RegFile.write, Ne.symm hne] at ht
      exact hsf.rangeInv v rV a' hknV hrawV hav ht

/-- Frame relation between source and target frames. -/
inductive UnboxIntsFrameRel (env : UnboxIntsEnv edit hpwf hsrc htgt) : Frame → Frame → Prop where
  | external {fS fT : Frame} :
      FrameAgreement env.extLayout fS fT →
      UnboxIntsFrameRel env fS fT
  | aligned {fS fT : Frame} (b pos : Nat)
      (oldBlk midBlk newBlk : ssa.SsaBlock)
      (hbm : IntBlockMap edit.analysis.original.val_types.val.length
        edit.analysis.kinds edit.analysis.live edit.shadow oldBlk midBlk)
      (htr : Unbox.TerminatorRewrite edit.masks edit.shadow midBlk newBlk) :
      fS.point.modAtom = env.modAtom →
      fT.point.modAtom = env.modAtom →
      edit.analysis.original.blocks.val[b]? = some oldBlk →
      edit.rewritten.val[b]? = some midBlk →
      edit.remapped.val[b]? = some newBlk →
      pos ≤ oldBlk.instrs.val.length →
      fS.point.pc = CoreToFullSsa.blockPc edit.analysis.original env.base b + pos →
      fT.point.pc = CoreToFullSsa.blockPc env.after env.base b +
        intTargetOffset hbm.boxes hbm.chunks pos →
      UnboxIntsRegs env b pos fS.regs fT.regs →
      fS.handlers = [] → fT.handlers = [] →
      fS.caught = none → fT.caught = none →
      UnboxIntsFrameRel env fS fT
  | constShadow {fS fT : Frame} (b pos : Nat)
      (oldBlk midBlk newBlk : ssa.SsaBlock)
      (hbm : IntBlockMap edit.analysis.original.val_types.val.length
        edit.analysis.kinds edit.analysis.live edit.shadow oldBlk midBlk)
      (htr : Unbox.TerminatorRewrite edit.masks edit.shadow midBlk newBlk)
      (dst raw : ssa.ValId) (c : I64) (sRegs0 tRegs0 : RegFile) :
      fS.point.modAtom = env.modAtom →
      fT.point.modAtom = env.modAtom →
      edit.analysis.original.blocks.val[b]? = some oldBlk →
      edit.rewritten.val[b]? = some midBlk →
      edit.remapped.val[b]? = some newBlk →
      oldBlk.instrs.val[pos]? = some (.ConstSmall dst c) →
      hbm.chunks[pos]? = some [.ConstSmall dst c, .ConstSmall raw c] →
      dst.val < edit.analysis.original.val_types.val.length →
      Known edit.analysis.live dst →
      edit.analysis.kinds.val[dst.val]? = some (.Const c) →
      edit.shadow.val[dst.val]? = some raw →
      fS.point.pc = CoreToFullSsa.blockPc edit.analysis.original env.base b + (pos + 1) →
      fT.point.pc = CoreToFullSsa.blockPc env.after env.base b +
        (intTargetOffset hbm.boxes hbm.chunks pos + 1) →
      UnboxIntsRegs env b pos sRegs0 tRegs0 →
      fS.regs = sRegs0.write (CoreToFullSsa.slot env.entry dst) (.int c.val) →
      fT.regs = tRegs0.write (CoreToFullSsa.slot env.entry dst) (.int c.val) →
      fS.handlers = [] → fT.handlers = [] →
      fS.caught = none → fT.caught = none →
      UnboxIntsFrameRel env fS fT
  | arithBox {fS fT : Frame} (b pos : Nat)
      (oldBlk midBlk newBlk : ssa.SsaBlock)
      (hbm : IntBlockMap edit.analysis.original.val_types.val.length
        edit.analysis.kinds edit.analysis.live edit.shadow oldBlk midBlk)
      (htr : Unbox.TerminatorRewrite edit.masks edit.shadow midBlk newBlk)
      (op : U8) (dst l r raw : ssa.ValId) (a bVal : Int64)
      (af : ArithmeticFacts facts fi op l r) (tRegs0 : RegFile) :
      fS.point.modAtom = env.modAtom →
      fT.point.modAtom = env.modAtom →
      edit.analysis.original.blocks.val[b]? = some oldBlk →
      edit.rewritten.val[b]? = some midBlk →
      edit.remapped.val[b]? = some newBlk →
      oldBlk.instrs.val[pos]? = some (arithmeticRow op dst l r) →
      (∃ sl sr, hbm.chunks[pos]? = some [arithmeticRow op raw sl sr, .BoxI64 dst raw]) →
      dst.val < edit.analysis.original.val_types.val.length →
      Known edit.analysis.live dst →
      edit.analysis.kinds.val[dst.val]? = some (.Arith op l r) →
      edit.shadow.val[dst.val]? = some raw →
      af.leftRange.1.val ≤ a.toInt → a.toInt ≤ af.leftRange.2.val →
      af.rightRange.1.val ≤ bVal.toInt → bVal.toInt ≤ af.rightRange.2.val →
      fS.regs (CoreToFullSsa.slot env.entry l) = some (.int a.toInt) →
      fS.regs (CoreToFullSsa.slot env.entry r) = some (.int bVal.toInt) →
      fS.point.pc = CoreToFullSsa.blockPc edit.analysis.original env.base b + pos →
      fT.point.pc = CoreToFullSsa.blockPc env.after env.base b +
        (intTargetOffset hbm.boxes hbm.chunks pos + 1) →
      UnboxIntsRegs env b pos fS.regs tRegs0 →
      fT.regs = tRegs0.write (CoreToFullSsa.slot env.entry raw)
        (.i64 (Int64.ofInt ((SpecLoop.arithmeticOp op).eval a.toInt bVal.toInt))) →
      fS.handlers = [] → fT.handlers = [] →
      fS.caught = none → fT.caught = none →
      UnboxIntsFrameRel env fS fT
  | boxPrologue {fS fT : Frame} (b j : Nat)
      (oldBlk midBlk newBlk : ssa.SsaBlock)
      (hbm : IntBlockMap edit.analysis.original.val_types.val.length
        edit.analysis.kinds edit.analysis.live edit.shadow oldBlk midBlk)
      (htr : Unbox.TerminatorRewrite edit.masks edit.shadow midBlk newBlk) :
      fS.point.modAtom = env.modAtom →
      fT.point.modAtom = env.modAtom →
      edit.analysis.original.blocks.val[b]? = some oldBlk →
      edit.rewritten.val[b]? = some midBlk →
      edit.remapped.val[b]? = some newBlk →
      j < hbm.boxes.length →
      fS.point.pc = CoreToFullSsa.blockPc edit.analysis.original env.base b →
      fT.point.pc = CoreToFullSsa.blockPc env.after env.base b + j →
      UnboxIntsPrologueRegs env b hbm.boxes j fS.regs fT.regs →
      fS.handlers = [] → fT.handlers = [] →
      fS.caught = none → fT.caught = none →
      UnboxIntsFrameRel env fS fT

/-- Continuation relation between source and target stack continuations. -/
inductive UnboxIntsContRel (env : UnboxIntsEnv edit hpwf hsrc htgt) :
    Continuation → Continuation → Prop where
  | external {cS cT : Continuation} :
      ContinuationAgreement env.extLayout cS cT →
      UnboxIntsContRel env cS cT
  | inFi {cS cT : Continuation} (b pos : Nat)
      (oldBlk midBlk newBlk : ssa.SsaBlock)
      (hbm : IntBlockMap edit.analysis.original.val_types.val.length
        edit.analysis.kinds edit.analysis.live edit.shadow oldBlk midBlk)
      (htr : Unbox.TerminatorRewrite edit.masks edit.shadow midBlk newBlk)
      (ins : ssa.SsaInstr) :
      cS.frame.point.modAtom = env.modAtom →
      cT.frame.point.modAtom = env.modAtom →
      edit.analysis.original.blocks.val[b]? = some oldBlk →
      edit.rewritten.val[b]? = some midBlk →
      edit.remapped.val[b]? = some newBlk →
      oldBlk.instrs.val[pos]? = some ins →
      hbm.chunks[pos]? = some [ins] →
      (∀ d, d ∈ verifierDestinations ins → d.val < edit.analysis.original.val_types.val.length ∧
        ¬ Known edit.analysis.live d) →
      (∀ v raw, ins ≠ .BoxI64 v raw) →
      (∀ d n, ins ≠ .ConstSmall d n) →
      (∀ d s fl, ins ≠ .UnboxI64 d s fl) →
      (∀ op d l r, ins ≠ arithmeticRow op d l r) →
      cS.frame.point.pc = CoreToFullSsa.blockPc edit.analysis.original env.base b + (pos + 1) →
      cT.frame.point.pc = CoreToFullSsa.blockPc env.after env.base b +
        (intTargetOffset hbm.boxes hbm.chunks pos + 1) →
      UnboxIntsRegs env b pos cS.frame.regs cT.frame.regs →
      cS.frame.handlers = [] → cT.frame.handlers = [] →
      cS.frame.caught = none → cT.frame.caught = none →
      cT.dst = cS.dst →
      cT.workerDsts = cS.workerDsts →
      (∀ d, d ∈ cS.workerDsts.getD [cS.dst] →
        ∃ vd, vd ∈ verifierDestinations ins ∧ d = CoreToFullSsa.slot env.entry vd) →
      UnboxIntsContRel env cS cT

/-- Whole-state simulation relation for `unbox_ints`, carrying source reachability so
runtime fact certificates (`FactRuntime` / `FactStackRuntime`) apply directly at every
`arithmeticRow` site. -/
structure UnboxIntsRel (env : UnboxIntsEnv edit hpwf hsrc htgt)
    {World : Type} (runtime : Runtime World) (s t : State World) : Prop where
  frame : UnboxIntsFrameRel env s.frame t.frame
  stack : List.Forall₂ (UnboxIntsContRel env) s.stack t.stack
  proc : t.process = s.process
  sReach : ProgramReachable runtime source s

/-- Stutter rank for `unbox_ints` (strictly decreases on every target-only silent step:
`boxPrologue`, `constShadow`, and the first step of `Arith`!). -/
def unboxIntsRank (env : UnboxIntsEnv edit hpwf hsrc htgt) {World : Type}
    (t _s : State World) : Nat :=
  (env.base + env.lenT + 1) - t.frame.point.pc

end UnboxIntsEnv

end BeamcProofs.Opt.Extracted.UnboxScalar


