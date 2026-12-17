/-
  Verifier Bridge for `opt.unbox.unbox_floats`:
  1. `BoxReuseDom.ofVerifyCode`: constructs the SSA dominance/availability certificate
     `BoxReuseDom f` directly from `ssa.verify.verify_code f = ok 0#u8` (plus the single
     U32 instruction-index bound and `defsUnique`), eliminating manual dominance proofs for
     `FKind.Box raw` (`ShadowSource.reuse`).
  2. `ProductionOptStage.ofUnboxFloatsVerified`: verified-entry `ProductionOptStage` constructor
     for `opt.unbox.unbox_floats` matching `ProductionOptStage.ofBsmVerified`.
-/
import BeamcProofs.Opt.Extracted.UnboxFloatsDriver
import BeamcProofs.Ssa.VerifyDom
import BeamcProofs.Ssa.VerifyBuildSegments
import BeamcProofs.Opt.Extracted.VerifyValueBounds

namespace BeamcProofs.Opt.Extracted.Unbox

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)
open BeamcProofs.Ssa (DomIntervalsClosed AllUsesOK DefTableSound SsaDefSite
  SegmentNumbered InDomInterval CheckedUse BuildSegmentsSpec
  blockBase segOffset segEdgeCount edgeOf termTargets
  segOffset_zero segOffset_succ segOffset_mono
  verify_code_dom_sound build_segments_sound verify_struct instr_edge_eq
  bind_eq_ok push_ok)

section VerifyBridge

private theorem edgeOf_of_instrFailBlock {ins : ssa.SsaInstr} {fb : ssa.BlockId}
    (h : Bsm.InstrFailBlock ins fb) : edgeOf ins = some fb := by
  cases ins with
  | UnboxI64 _ _ f => simp [Bsm.InstrFailBlock] at h; subst h; rfl
  | Add _ _ _ o => cases o with | none => simp [Bsm.InstrFailBlock] at h | some f => simp [Bsm.InstrFailBlock] at h; subst h; rfl
  | Sub _ _ _ o => cases o with | none => simp [Bsm.InstrFailBlock] at h | some f => simp [Bsm.InstrFailBlock] at h; subst h; rfl
  | Mul _ _ _ o => cases o with | none => simp [Bsm.InstrFailBlock] at h | some f => simp [Bsm.InstrFailBlock] at h; subst h; rfl
  | IntDiv _ _ _ f => simp [Bsm.InstrFailBlock] at h; subst h; rfl
  | IntRem _ _ _ f => simp [Bsm.InstrFailBlock] at h; subst h; rfl
  | Prim _ _ _ o => cases o with | none => simp [Bsm.InstrFailBlock] at h | some f => simp [Bsm.InstrFailBlock] at h; subst h; rfl
  | _ => simp [Bsm.InstrFailBlock] at h

private theorem termTargets_of_termJumpEdge {tm : ssa.SsaTerm} {dst : ssa.BlockId}
    {args : List ssa.ValId} (h : Bsm.TermJumpEdge tm dst args) : dst ∈ termTargets tm := by
  cases h with
  | jump => simp [termTargets]
  | branchYes => simp [termTargets]
  | branchNo => simp [termTargets]

private theorem extend_from_slice_valId_val {v xs out : alloc.vec.Vec ssa.ValId}
    (h : alloc.vec.Vec.extend_from_slice ssa.ValId.Insts.CoreCloneClone v xs.deref = ok out) :
    out.val = v.val ++ xs.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · simp only [bind_tc_eq] at h
    have hcl : List.clone ssa.ValId.Insts.CoreCloneClone.clone xs.deref.val = ok ⟨xs.deref.val, rfl⟩ := by
      have hgo : ∀ (l : List ssa.ValId),
          List.clone ssa.ValId.Insts.CoreCloneClone.clone l = ok ⟨l, rfl⟩ := by
        intro l; induction l with
        | nil => rfl
        | cons a tl ih =>
          unfold List.clone at ih ⊢
          simp only [List.mapM_with_length, bind_tc_eq]
          have ha : ssa.ValId.Insts.CoreCloneClone.clone a = ok a := rfl
          rw [ih, bind_ok, ha, bind_ok]; rfl
      exact hgo _
    rw [hcl, bind_ok] at h
    have houtEq := Result.ok_injective h
    rw [← houtEq]
    simp [alloc.vec.Vec.from, alloc.vec.Vec.deref, alloc.vec.Vec.val]
  · simp at h

private theorem term_uses_mem_of_jumpEdge {tm : ssa.SsaTerm} {dst : ssa.BlockId}
    {args : List ssa.ValId} {us : alloc.vec.Vec ssa.ValId}
    (h : Bsm.TermJumpEdge tm dst args)
    (hus : ssa.verify.term_uses tm (alloc.vec.Vec.new ssa.ValId) = ok us) :
    ∀ u ∈ args, u ∈ us.val := by
  cases h with
  | @jump _ jargs =>
    unfold ssa.verify.term_uses at hus
    have hval := extend_from_slice_valId_val hus
    intro u hu; rw [hval]; simp [alloc.vec.Vec.new, hu]
  | @branchYes cond _ ys _ ns =>
    unfold ssa.verify.term_uses at hus
    obtain ⟨v1, hv1, hus⟩ := (bind_eq_ok _ _ _).mp hus
    obtain ⟨v2, hv2, hus⟩ := (bind_eq_ok _ _ _).mp hus
    have h1 := push_ok _ _ _ hv1
    have h2 := extend_from_slice_valId_val hv2
    have h3 := extend_from_slice_valId_val hus
    intro u hu; rw [h3, h2, h1]; simp [hu]
  | @branchNo cond _ ys _ ns =>
    unfold ssa.verify.term_uses at hus
    obtain ⟨v1, hv1, hus⟩ := (bind_eq_ok _ _ _).mp hus
    obtain ⟨v2, hv2, hus⟩ := (bind_eq_ok _ _ _).mp hus
    have h1 := push_ok _ _ _ hv1
    have h2 := extend_from_slice_valId_val hv2
    have h3 := extend_from_slice_valId_val hus
    intro u hu; rw [h3, h2, h1]; simp [hu]

private theorem instr_uses_prim_val {dsts args : Specret.Values} {op : ssa.PrimOp}
    {fail : Option ssa.BlockId} {us : alloc.vec.Vec ssa.ValId}
    (hus : ssa.verify.instr_uses (.Prim dsts op args fail) (alloc.vec.Vec.new ssa.ValId) = ok us) :
    us.val = args.val := by
  unfold ssa.verify.instr_uses at hus
  have hval := extend_from_slice_valId_val hus
  simpa [alloc.vec.Vec.new] using hval

private theorem instr_defs_subset_verifierDestinations {ins : ssa.SsaInstr}
    {vals : alloc.vec.Vec ssa.ValId}
    (h : ssa.verify.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok vals) :
    ∀ v ∈ vals.val, v ∈ verifierDestinations ins := by
  intro v hv
  have hmem := Bsm.instr_defs_subset_allInstrDests h v hv
  cases ins <;> simp [Bsm.allInstrDests, CoreToFullSsa.instrDests, verifierDestinations] at hmem ⊢ <;> exact hmem

/-- Helper: under `defsUnique`, any `v` appearing in `blk.params.val` at block `b` cannot
appear as an instruction destination anywhere, nor as a parameter of a different block. -/
private theorem defsUnique_param_unique {f : ssa.SsaFunction}
    (hnd : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    {b1 b2 : Nat} {blk1 blk2 : ssa.SsaBlock} {v : ssa.ValId}
    (hb1 : f.blocks.val[b1]? = some blk1) (hb2 : f.blocks.val[b2]? = some blk2)
    (hp1 : v ∈ blk1.params.val) :
    (v ∈ blk2.params.val → b1 = b2) ∧
    (∀ ins ∈ blk2.instrs.val, v ∉ verifierDestinations ins) := by
  have hdisj : ∀ {α : Type} {l : List (List α)} {i j : Nat} {a b : List α},
      l.flatten.Nodup → l[i]? = some a → l[j]? = some b → i ≠ j → ∀ x ∈ a, x ∉ b := by
    intro α l; induction l with
    | nil => intro _ _ _ _ _ hi; simp at hi
    | cons y ys ih =>
      intro i j a b hn hi hj hne x hxa hxb
      simp only [List.flatten_cons, List.nodup_append] at hn
      cases i with
      | zero =>
        cases j with
        | zero => exact hne rfl
        | succ j' =>
          simp at hi; subst hi
          exact hn.2.2 x hxa x (List.mem_flatten.mpr ⟨b, List.mem_of_getElem? hj, hxb⟩) rfl
      | succ i' =>
        cases j with
        | zero =>
          simp at hj; subst hj
          exact hn.2.2 x hxb x (List.mem_flatten.mpr ⟨a, List.mem_of_getElem? hi, hxa⟩) rfl
        | succ j' =>
          exact ih hn.2.1 hi hj (fun h => hne (congrArg Nat.succ h)) x hxa hxb
  have hsub : ∀ {α : Type} {l : List (List α)} {x : List α},
      l.flatten.Nodup → x ∈ l → x.Nodup := by
    intro α l x hn hx; induction l with
    | nil => cases hx
    | cons y ys ih =>
      simp only [List.flatten_cons, List.nodup_append] at hn
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hn.1
      · exact ih hn.2.1 hmem
  constructor
  · intro hp2
    by_contra hne
    have hm1 : (f.blocks.val.map verifierBlockDefinitions)[b1]? = some (verifierBlockDefinitions blk1) := by
      rw [List.getElem?_map, hb1]; rfl
    have hm2 : (f.blocks.val.map verifierBlockDefinitions)[b2]? = some (verifierBlockDefinitions blk2) := by
      rw [List.getElem?_map, hb2]; rfl
    exact hdisj (by simpa [List.flatMap] using hnd) hm1 hm2 hne v
      (by simp [verifierBlockDefinitions, hp1]) (by simp [verifierBlockDefinitions, hp2])
  · intro ins hins hvD
    by_cases hbeq : b1 = b2
    · subst hbeq
      cases Option.some.inj (hb1.symm.trans hb2)
      have hblkNd := hsub (by simpa [List.flatMap] using hnd)
        (List.mem_map.mpr ⟨blk1, List.mem_of_getElem? hb1, rfl⟩)
      simp only [verifierBlockDefinitions, List.nodup_append] at hblkNd
      exact hblkNd.2.2 v hp1 v (List.mem_flatMap.mpr ⟨ins, hins, hvD⟩) rfl
    · have hm1 : (f.blocks.val.map verifierBlockDefinitions)[b1]? = some (verifierBlockDefinitions blk1) := by
        rw [List.getElem?_map, hb1]; rfl
      have hm2 : (f.blocks.val.map verifierBlockDefinitions)[b2]? = some (verifierBlockDefinitions blk2) := by
        rw [List.getElem?_map, hb2]; rfl
      exact hdisj (by simpa [List.flatMap] using hnd) hm1 hm2 hbeq v
        (by simp [verifierBlockDefinitions, hp1])
        (by simp only [verifierBlockDefinitions, List.mem_append]
            exact Or.inr (List.mem_flatMap.mpr ⟨ins, hins, hvD⟩))

/-- Helper: under `defsUnique`, any `v` appearing as a destination of instruction `(b1, p1)`
uniquely determines `(b1, p1)` among all instruction destinations. -/
private theorem defsUnique_instr_unique {f : ssa.SsaFunction}
    (hnd : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    {b1 p1 b2 p2 : Nat} {blk1 blk2 : ssa.SsaBlock} {ins1 ins2 : ssa.SsaInstr} {v : ssa.ValId}
    (hb1 : f.blocks.val[b1]? = some blk1) (hp1 : blk1.instrs.val[p1]? = some ins1)
    (hb2 : f.blocks.val[b2]? = some blk2) (hp2 : blk2.instrs.val[p2]? = some ins2)
    (hv1 : v ∈ verifierDestinations ins1) (hv2 : v ∈ verifierDestinations ins2) :
    b1 = b2 ∧ p1 = p2 := by
  have hdisj : ∀ {α : Type} {l : List (List α)} {i j : Nat} {a b : List α},
      l.flatten.Nodup → l[i]? = some a → l[j]? = some b → i ≠ j → ∀ x ∈ a, x ∉ b := by
    intro α l; induction l with
    | nil => intro _ _ _ _ _ hi; simp at hi
    | cons y ys ih =>
      intro i j a b hn hi hj hne x hxa hxb
      simp only [List.flatten_cons, List.nodup_append] at hn
      cases i with
      | zero =>
        cases j with
        | zero => exact hne rfl
        | succ j' =>
          simp at hi; subst hi
          exact hn.2.2 x hxa x (List.mem_flatten.mpr ⟨b, List.mem_of_getElem? hj, hxb⟩) rfl
      | succ i' =>
        cases j with
        | zero =>
          simp at hj; subst hj
          exact hn.2.2 x hxb x (List.mem_flatten.mpr ⟨a, List.mem_of_getElem? hi, hxa⟩) rfl
        | succ j' =>
          exact ih hn.2.1 hi hj (fun h => hne (congrArg Nat.succ h)) x hxa hxb
  have hsub : ∀ {α : Type} {l : List (List α)} {x : List α},
      l.flatten.Nodup → x ∈ l → x.Nodup := by
    intro α l x hn hx; induction l with
    | nil => cases hx
    | cons y ys ih =>
      simp only [List.flatten_cons, List.nodup_append] at hn
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hn.1
      · exact ih hn.2.1 hmem
  have hbeq : b1 = b2 := by
    by_contra hne
    have hm1 : (f.blocks.val.map verifierBlockDefinitions)[b1]? = some (verifierBlockDefinitions blk1) := by
      rw [List.getElem?_map, hb1]; rfl
    have hm2 : (f.blocks.val.map verifierBlockDefinitions)[b2]? = some (verifierBlockDefinitions blk2) := by
      rw [List.getElem?_map, hb2]; rfl
    exact hdisj (by simpa [List.flatMap] using hnd) hm1 hm2 hne v
      (by simp only [verifierBlockDefinitions, List.mem_append]
          exact Or.inr (List.mem_flatMap.mpr ⟨ins1, List.mem_of_getElem? hp1, hv1⟩))
      (by simp only [verifierBlockDefinitions, List.mem_append]
          exact Or.inr (List.mem_flatMap.mpr ⟨ins2, List.mem_of_getElem? hp2, hv2⟩))
  subst hbeq
  cases Option.some.inj (hb1.symm.trans hb2)
  refine ⟨rfl, ?_⟩
  by_contra hpne
  have hblkNd := hsub (by simpa [List.flatMap] using hnd)
    (List.mem_map.mpr ⟨blk1, List.mem_of_getElem? hb1, rfl⟩)
  simp only [verifierBlockDefinitions, List.nodup_append] at hblkNd
  have hm1 : (blk1.instrs.val.map verifierDestinations)[p1]? = some (verifierDestinations ins1) := by
    rw [List.getElem?_map, hp1]; rfl
  have hm2 : (blk1.instrs.val.map verifierDestinations)[p2]? = some (verifierDestinations ins2) := by
    rw [List.getElem?_map, hp2]; rfl
  exact hdisj (by simpa [List.flatMap] using hblkNd.2.1) hm1 hm2 hpne v hv1 hv2

private theorem index_usize_val {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index_usize v i = ok x) : v.val[i.val]? = some x := by
  unfold alloc.vec.Vec.index_usize at h
  cases hget : v.val[i.val]? with
  | none => simp [hget] at h
  | some y =>
    simp [hget] at h
    subst h; rfl

private theorem u32_add_val {a b c : Std.U32} (h : a + b = ok c) : c.val = a.val + b.val := by
  by_cases hlt : a.val + b.val ≤ UScalar.max UScalarTy.U32
  · obtain ⟨out, hout, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp (UScalar.add_spec (x := a) (y := b) hlt)
    cases Result.ok_injective (h.symm.trans hout)
    exact hval
  · have hfail : a + b = fail .integerOverflow := by
      change UScalar.add a b = fail .integerOverflow
      unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
      split
      · rename_i hok; exact absurd (by scalar_tac) hlt
      · rfl
    rw [hfail] at h; simp at h

private theorem i64_hcast_usize_val (i : Std.Usize) (hi : i.val < 2 ^ 32) :
    (UScalar.hcast .I64 i : Std.I64).val = (i.val : Int) := by
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.numBits, Int.bmod]; omega

private theorem usize_of_lt_blocks {f : ssa.SsaFunction} {b : Nat} (hb : b < f.blocks.val.length) :
    ∃ bU : Std.Usize, bU.val = b := by
  have hmax : f.blocks.val.length ≤ Std.Usize.max := f.blocks.property
  exact ⟨UScalar.ofNatCore b (by scalar_tac), rfl⟩

private theorem usize_of_lt_instrs {blk : ssa.SsaBlock} {i : Nat} (hi : i < blk.instrs.val.length) :
    ∃ iU : Std.Usize, iU.val = i := by
  have hmax : blk.instrs.val.length ≤ Std.Usize.max := blk.instrs.property
  exact ⟨UScalar.ofNatCore i (by scalar_tac), rfl⟩

private theorem blockBase_add_segOffset_lt_next {f : ssa.SsaFunction}
    {b1 b2 : Nat} {blk1 blk2 : ssa.SsaBlock} {k1 k2 : Nat}
    (hb1 : f.blocks.val[b1]? = some blk1) (hb2 : f.blocks.val[b2]? = some blk2)
    (hk1 : k1 ≤ blk1.instrs.val.length) (hk2 : k2 ≤ blk2.instrs.val.length)
    (heq : blockBase f b1 + segOffset blk1.instrs.val k1 =
      blockBase f b2 + segOffset blk2.instrs.val k2) :
    b1 = b2 := by
  have hltBlock : ∀ {b : Nat} {blk : ssa.SsaBlock} {k : Nat},
      f.blocks.val[b]? = some blk → k ≤ blk.instrs.val.length →
      blockBase f b + segOffset blk.instrs.val k < blockBase f (b + 1) := by
    intro b blk k hb hk
    have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
    have hblkEq : f.blocks.val[b]'hblt = blk :=
      Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hb)
    have hsucc := BeamcProofs.Ssa.blockBase_succ hblt
    rw [hblkEq, BeamcProofs.Ssa.blockSegCount] at hsucc
    have hmono := segOffset_mono (instrs := blk.instrs.val) hk
    omega
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hltBlock hb1 hk1
    have h2 : blockBase f (b1 + 1) ≤ blockBase f b2 :=
      BeamcProofs.Ssa.blockBase_mono (Nat.succ_le_of_lt hlt)
    omega
  · have h1 := hltBlock hb2 hk2
    have h2 : blockBase f (b2 + 1) ≤ blockBase f b1 :=
      BeamcProofs.Ssa.blockBase_mono (Nat.succ_le_of_lt hgt)
    omega

/-- **Zero-interface Verifier Bridge for `BoxReuseDom` (`BoxReuseDom.ofVerifyCode`):**
Constructs `BoxReuseDom f` directly from `ssa.verify.verify_code f = ok 0#u8`, the single U32
instruction-index bound, and `defsUnique`, with ZERO manual dominance or availability proofs. -/
noncomputable def BoxReuseDom.ofVerifyCode {f : ssa.SsaFunction}
    (hverify : ssa.verify.verify_code f = ok 0#u8)
    (hinstrBound : (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (hdefsUnique : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup) :
    BoxReuseDom f := by
  have hdomEx := verify_code_dom_sound f hverify
  let g := Classical.choose hdomEx
  have hdomEx1 := Classical.choose_spec hdomEx
  let defs := Classical.choose hdomEx1
  have hdomEx2 := Classical.choose_spec hdomEx1
  let d := Classical.choose hdomEx2
  have hdomEx3 := Classical.choose_spec hdomEx2
  let idom := Classical.choose hdomEx3
  have hdomEx4 := Classical.choose_spec hdomEx3
  let s := Classical.choose hdomEx4
  have hdomEx5 := Classical.choose_spec hdomEx4
  let limit := Classical.choose hdomEx5
  have hdom := Classical.choose_spec hdomEx5
  have hg : ssa.verify.build_segments f = ok g := hdom.1
  have hclosed : DomIntervalsClosed g d := hdom.2.2.2.2.2.2.1
  have hall : AllUsesOK f g d := hdom.2.2.2.2.2.2.2.1
  have hdefs : DefTableSound { node := d.def_node, pos := d.def_pos } (SsaDefSite f g) :=
    hdom.2.2.2.2.2.2.2.2
  have hbs : BuildSegmentsSpec f g := build_segments_sound hinstrBound hg
  have hstruct := verify_struct f hverify
  -- Helper: any instruction index in any block of `f` is `< 2 ^ 32`
  have hblkInstrLt32 : ∀ {b : Nat} {blk : ssa.SsaBlock}, f.blocks.val[b]? = some blk →
      blk.instrs.val.length < 2 ^ 32 := by
    intro b blk hblk
    have hle : blk.instrs.val.length ≤ (f.blocks.val.map (fun bl => bl.instrs.val.length)).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨blk, List.mem_of_getElem? hblk, rfl⟩)
    omega
  -- Helper: for any `IsFloatBoxDef f v raw` at `(bv, pv)` and any `SsaDefSite f g v.val dn dp`,
  -- `dn.val = blockBase f bv + segOffset blkv.instrs.val pv` and `dp.val = (pv : Int)`!
  have hboxSitePin : ∀ {v raw : ssa.ValId} {bv pv : Nat} {blkv : ssa.SsaBlock}
      {dsts args : Specret.Values} {dn : Std.U32} {dp : Std.I64},
      f.blocks.val[bv]? = some blkv →
      blkv.instrs.val[pv]? = some (.Prim dsts .FloatBox args none) →
      dsts.val = [v] → args.val = [raw] →
      SsaDefSite f g v.val dn dp →
      dn.val = blockBase f bv + segOffset blkv.instrs.val pv ∧ dp.val = (pv : Int) := by
    intro v raw bv pv blkv dsts args dn dp hblkv hinsv hdv hav hsite
    have hvDest : v ∈ verifierDestinations (.Prim dsts .FloatBox args none) := by
      simp [verifierDestinations, hdv]
    cases hsite with
    | parameter b blk hblock _ hval _ =>
      obtain ⟨val, hvalMem, hvalEq⟩ := hval
      have hvEq : val = v := UScalar.eq_of_val_eq hvalEq
      subst hvEq
      exact False.elim ((defsUnique_param_unique hdefsUnique (index_usize_val hblock) hblkv hvalMem).2
        _ (List.mem_of_getElem? hinsv) hvDest)
    | destination b i blk ins base segment values hblock hinstr hbase hseg hdefsI hval hpos =>
      obtain ⟨val, hvalMem, hvalEq⟩ := hval
      have hvEq : val = v := UScalar.eq_of_val_eq hvalEq
      subst hvEq
      have hvDest2 := instr_defs_subset_verifierDestinations hdefsI val hvalMem
      have hbAt := index_usize_val hblock
      have hiAt := index_usize_val hinstr
      obtain ⟨hbeq, hpeq⟩ := defsUnique_instr_unique hdefsUnique hbAt hiAt hblkv hinsv hvDest2 hvDest
      have hblt : b.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hbAt).1
      have hilt : i.val < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hiAt).1
      cases Option.some.inj ((hbeq ▸ hbAt).symm.trans hblkv)
      cases Option.some.inj ((hpeq ▸ hiAt).symm.trans hinsv)
      have hbaseVal : base.val = blockBase f b.val := by
        have h1 := index_usize_val hbase
        have h2 := hbs.base_val b.val hblt
        have h3 := List.getElem?_eq_getElem (by rw [hbs.base_len]; exact hblt : b.val < g.base.val.length)
        rw [h1] at h3; cases Option.some.inj h3; exact h2
      have hsegVal : segment.val = segOffset blkv.instrs.val i.val := by
        have hblkEq : f.blocks.val[b.val]'hblt = blkv :=
          Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hbAt)
        simpa [hblkEq] using hbs.seg_of_val b i hblt (by simpa [hblkEq] using hilt) segment hseg
      rcases hpos with ⟨_, hadd, rfl⟩ | ⟨_, _, hedge, _, _, _⟩
      · have hdnVal := u32_add_val hadd
        have hiLt32 : i.val < 2 ^ 32 := by
          have := hblkInstrLt32 hbAt; omega
        refine ⟨by rw [hdnVal, hbaseVal, hsegVal, hbeq, hpeq], ?_⟩
        rw [i64_hcast_usize_val i hiLt32, hpeq]
      · rw [instr_edge_eq] at hedge
        simp [edgeOf] at hedge
  -- Helper: for any `IsFloatBoxDef f v raw` at `(bv, pv)`, `CheckedUse d raw (node(bv, pv)) pv`!
  have hboxRawUse : ∀ {v raw : ssa.ValId} {bv pv : Nat} {blkv : ssa.SsaBlock}
      {dsts args : Specret.Values},
      f.blocks.val[bv]? = some blkv →
      blkv.instrs.val[pv]? = some (.Prim dsts .FloatBox args none) →
      dsts.val = [v] → args.val = [raw] →
      ∃ (nodeV : Std.U32) (pvU : Std.Usize),
        nodeV.val = blockBase f bv + segOffset blkv.instrs.val pv ∧
        pvU.val = pv ∧
        CheckedUse d raw nodeV (UScalar.hcast .I64 pvU) := by
    intro v raw bv pv blkv dsts args hblkv hinsv _ hav
    have hbvLt : bv < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblkv).1
    have hpvLt : pv < blkv.instrs.val.length := (List.getElem?_eq_some_iff.mp hinsv).1
    obtain ⟨bvU, hbvU⟩ := usize_of_lt_blocks hbvLt
    obtain ⟨pvU, hpvU⟩ := usize_of_lt_instrs hpvLt
    have hblkEq : f.blocks.val[bvU.val]'(hbvU ▸ hbvLt) = blkv :=
      Option.some.inj ((List.getElem?_eq_getElem (hbvU ▸ hbvLt)).symm.trans (hbvU ▸ hblkv))
    have hinsEq : (f.blocks.val[bvU.val]'(hbvU ▸ hbvLt)).instrs.val[pvU.val]'(by rw [hblkEq, hpvU]; exact hpvLt) =
        .Prim dsts .FloatBox args none := by
      have h1 := List.getElem?_eq_getElem (by rw [hblkEq, hpvU]; exact hpvLt : pvU.val < (f.blocks.val[bvU.val]'(hbvU ▸ hbvLt)).instrs.val.length)
      have h2 : (f.blocks.val[bvU.val]'(hbvU ▸ hbvLt)).instrs.val[pvU.val]? = some (.Prim dsts .FloatBox args none) := by
        rw [hblkEq, hpvU]; exact hinsv
      exact Option.some.inj (h1.symm.trans h2)
    obtain ⟨uses, base, segment, node, hused, hbase, hseg, hnode, hchecks⟩ :=
      (hall bvU (hbvU ▸ hbvLt)).2 pvU (by rw [hblkEq, hpvU]; exact hpvLt)
    rw [hinsEq] at hused
    have husesVal := instr_uses_prim_val hused
    have hrawIn : raw ∈ uses.val := by rw [husesVal, hav]; simp
    have hbaseVal : base.val = blockBase f bv := by
      have h1 := index_usize_val hbase
      have h2 := hbs.base_val bv hbvLt
      have h3 := List.getElem?_eq_getElem (by rw [hbs.base_len]; exact hbvLt : bv < g.base.val.length)
      rw [hbvU] at h1; rw [h1] at h3; cases Option.some.inj h3; exact h2
    have hsegVal : segment.val = segOffset blkv.instrs.val pv := by
      have h1 := hbs.seg_of_val bvU pvU (hbvU ▸ hbvLt) (by rw [hblkEq, hpvU]; exact hpvLt) segment hseg
      simpa [hblkEq, hpvU] using h1
    exact ⟨node, pvU, by rw [u32_add_val hnode, hbaseVal, hsegVal], hpvU, hchecks raw hrawIn⟩
  -- Helper: `InDomInterval` transitivity + irreflexivity (strict pre/post interval nesting)
  have hdomStrictCycle : ∀ {a b : Nat}, a ≠ b → InDomInterval d a b → InDomInterval d b a → False := by
    intro a b hne hab hba
    rcases hab with rfl | ⟨_, _, _, _, _, _, hpre1, _⟩
    · exact hne rfl
    · rcases hba with rfl | ⟨_, _, _, _, _, _, hpre2, _⟩
      · exact hne rfl
      · omega
  have hdomTrans : ∀ {a b c : Nat}, InDomInterval d a b → InDomInterval d b c → InDomInterval d a c := by
    intro a b c hab hbc
    rcases hab with rfl | ⟨hp1, hq1, hp2, hq2, hna, hnb, hpre1, hpost1⟩
    · exact hbc
    · rcases hbc with rfl | ⟨_, _, hp3, hq3, _, hnc, hpre2, hpost2⟩
      · exact Or.inr ⟨hp1, hq1, hp2, hq2, hna, hnb, hpre1, hpost1⟩
      · exact Or.inr ⟨hp1, hq1, hp3, hq3, hna, hnc, by omega, by omega⟩
  -- Main `BoxReuseDom f` construction!
  refine {
    reach := fun b pos =>
      ∃ blk, f.blocks.val[b]? = some blk ∧ pos ≤ blk.instrs.val.length ∧
        SegmentNumbered d (blockBase f b + segOffset blk.instrs.val pos)
    avail := fun b pos v =>
      ∃ blk, f.blocks.val[b]? = some blk ∧ pos ≤ blk.instrs.val.length ∧
        ∃ (hv : v.val < d.def_node.val.length),
          let dn := d.def_node.val[v.val]
          dn ≠ ssa.verify.NONE ∧
          ((dn.val = blockBase f b + segOffset blk.instrs.val pos ∧
              ∃ hp : v.val < d.def_pos.val.length, d.def_pos.val[v.val].val < (pos : Int)) ∨
           (dn.val ≠ blockBase f b + segOffset blk.instrs.val pos ∧
              InDomInterval d dn.val (blockBase f b + segOffset blk.instrs.val pos)))
    reach_entry := by
      have h0Lt : 0 < f.blocks.val.length := hstruct.1.1
      refine ⟨f.blocks.val[0]'h0Lt, List.getElem?_eq_getElem h0Lt, Nat.zero_le _, ?_⟩
      simpa [BeamcProofs.Ssa.blockBase_zero, segOffset_zero] using hclosed.entry_numbered
    reach_step_instr := by
      intro b pos blk ins hblk hins ⟨blk', hblk', _, hnum⟩
      cases Option.some.inj (hblk'.symm.trans hblk)
      have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
      have hplt : pos < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
      have hblkEq : f.blocks.val[b]'hblt = blk :=
        Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hblk)
      refine ⟨blk, hblk, Nat.succ_le_of_lt hplt, ?_⟩
      rw [segOffset_succ hplt]
      unfold segEdgeCount
      cases hedge : (edgeOf (blk.instrs.val[pos]'hplt)).isSome with
      | false => simpa using hnum
      | true =>
        have hltOff : segOffset blk.instrs.val pos < segOffset blk.instrs.val blk.instrs.val.length := by
          have h1 := segOffset_succ hplt
          have h2 := segOffset_mono (instrs := blk.instrs.val) (by omega : pos + 1 ≤ blk.instrs.val.length)
          simp only [segEdgeCount, hedge, ↓reduceIte] at h1; omega
        have hse := hbs.intra_edge b hblt (segOffset blk.instrs.val pos) (by simpa [hblkEq] using hltOff)
        simpa [Nat.add_assoc] using hclosed.edge_numbered hse hnum
    reach_step_jump := by
      intro b blk dst dstBlk args hblk hedge hdst ⟨blk', hblk', _, hnum⟩
      cases Option.some.inj (hblk'.symm.trans hblk)
      have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
      have hdstLt : dst.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hdst).1
      have hblkEq : f.blocks.val[b]'hblt = blk :=
        Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hblk)
      have hse := hbs.term_edge b hblt dst (by rw [hblkEq]; exact termTargets_of_termJumpEdge hedge) hdstLt
      refine ⟨dstBlk, hdst, Nat.zero_le _, ?_⟩
      rw [segOffset_zero, Nat.add_zero]
      exact hclosed.edge_numbered (by simpa [hblkEq] using hse) hnum
    reach_step_fail := by
      intro b pos blk ins fb fbBlk hblk hins hfail hfb ⟨blk', hblk', _, hnum⟩
      cases Option.some.inj (hblk'.symm.trans hblk)
      have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
      have hplt : pos < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
      have hfbLt : fb.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hfb).1
      have hblkEq : f.blocks.val[b]'hblt = blk :=
        Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hblk)
      have hinsEq : blk.instrs.val[pos]'hplt = ins :=
        Option.some.inj ((List.getElem?_eq_getElem hplt).symm.trans hins)
      have hse := hbs.fail_edge b hblt pos (by simpa [hblkEq] using hplt) fb
        (by simpa [hblkEq, hinsEq] using edgeOf_of_instrFailBlock hfail) hfbLt
      refine ⟨fbBlk, hfb, Nat.zero_le _, ?_⟩
      rw [segOffset_zero, Nat.add_zero]
      exact hclosed.edge_numbered (by simpa [hblkEq] using hse) hnum
    box_ne_raw := by
      intro v raw ⟨bv, pv, blkv, dsts, args, hblkv, hinsv, hdv, hav⟩ heq
      subst heq
      obtain ⟨nodeV, pvU, hnodeV, hpvU, hvLt, hmarked, hlocal | hcross⟩ :=
        hboxRawUse hblkv hinsv hdv hav
      · have hpLt : v.val < d.def_pos.val.length := hdefs.1 ▸ hvLt
        have hsite := hdefs.2 v.val _ _ (List.getElem?_eq_getElem hvLt) (List.getElem?_eq_getElem hpLt) hmarked
        obtain ⟨_, hdpVal⟩ := hboxSitePin hblkv hinsv hdv hav hsite
        obtain ⟨_, _, hltPos⟩ := hlocal
        have hpvLt32 : pv < 2 ^ 32 := by
          have := hblkInstrLt32 hblkv
          have := (List.getElem?_eq_some_iff.mp hinsv).1; omega
        rw [i64_hcast_usize_val pvU (hpvU ▸ hpvLt32), hpvU, hdpVal] at hltPos
        omega
      · have hpLt : v.val < d.def_pos.val.length := hdefs.1 ▸ hvLt
        have hsite := hdefs.2 v.val _ _ (List.getElem?_eq_getElem hvLt) (List.getElem?_eq_getElem hpLt) hmarked
        obtain ⟨hdnVal, _⟩ := hboxSitePin hblkv hinsv hdv hav hsite
        exact hcross.1 (UScalar.eq_of_val_eq (hdnVal.trans hnodeV.symm))
    entry_no_box := by
      intro v raw ⟨bv, pv, blkv, dsts, args, hblkv, hinsv, hdv, hav⟩
        ⟨blk0, _, _, hvLt, hmarked, hcase⟩
      have hpLt : v.val < d.def_pos.val.length := hdefs.1 ▸ hvLt
      have hsite := hdefs.2 v.val _ _ (List.getElem?_eq_getElem hvLt) (List.getElem?_eq_getElem hpLt) hmarked
      obtain ⟨_, hdpVal⟩ := hboxSitePin hblkv hinsv hdv hav hsite
      rw [BeamcProofs.Ssa.blockBase_zero, segOffset_zero, Nat.add_zero] at hcase
      rcases hcase with ⟨_, _, hlt0⟩ | ⟨hne0, hin0⟩
      · omega
      · exact hne0 (hclosed.entry _ hin0)
    box_raw_not_param_at_avail := by
      intro b blk v raw hblk _ ⟨bv, pv, blkv, dsts, args, hblkv, hinsv, hdv, hav⟩
        ⟨blk', hblk', _, hvLt, hmarked, hcase⟩ hrawPar
      cases Option.some.inj (hblk'.symm.trans hblk)
      have hpLt : v.val < d.def_pos.val.length := hdefs.1 ▸ hvLt
      have hsiteV := hdefs.2 v.val _ _ (List.getElem?_eq_getElem hvLt) (List.getElem?_eq_getElem hpLt) hmarked
      obtain ⟨hdnV, hdpV⟩ := hboxSitePin hblkv hinsv hdv hav hsiteV
      rw [segOffset_zero, Nat.add_zero] at hcase
      have hdomVtoB : (d.def_node.val[v.val]'hvLt).val ≠ blockBase f b ∧
          InDomInterval d (d.def_node.val[v.val]'hvLt).val (blockBase f b) := by
        rcases hcase with ⟨_, _, hlt0⟩ | hcross
        · omega
        · exact hcross
      -- Meanwhile, `v := FloatBox raw` uses `raw`, and `raw ∈ blk.params.val` has `def_node[raw] = blockBase f b`!
      obtain ⟨nodeV, _, hnodeV, _, hrawLt, hrawMarked, hrawCase⟩ := hboxRawUse hblkv hinsv hdv hav
      have hrawPLt : raw.val < d.def_pos.val.length := hdefs.1 ▸ hrawLt
      have hsiteRaw := hdefs.2 raw.val _ _ (List.getElem?_eq_getElem hrawLt) (List.getElem?_eq_getElem hrawPLt) hrawMarked
      have hdnRaw : (d.def_node.val[raw.val]'hrawLt).val = blockBase f b := by
        cases hsiteRaw with
        | parameter bR blkR hblkR hbaseR hvalR _ =>
          obtain ⟨valR, hvalRMem, hvalREq⟩ := hvalR
          have hEqR : valR = raw := UScalar.eq_of_val_eq hvalREq
          subst valR
          have hbEq := (defsUnique_param_unique hdefsUnique hblk (index_usize_val hblkR) hrawPar).1 hvalRMem
          have hbRLt : bR.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp (index_usize_val hblkR)).1
          have h1 := index_usize_val hbaseR
          have h2 := hbs.base_val bR.val hbRLt
          have h3 := List.getElem?_eq_getElem (by rw [hbs.base_len]; exact hbRLt : bR.val < g.base.val.length)
          rw [h1] at h3
          have h4 := Option.some.inj h3
          rw [h4, h2, ← hbEq]
        | destination bR _ blkR insR _ _ valuesR hblkR hinstrR _ _ hdefsR hvalR _ =>
          obtain ⟨valR, hvalRMem, hvalREq⟩ := hvalR
          have hEqR : valR = raw := UScalar.eq_of_val_eq hvalREq
          subst valR
          exact False.elim ((defsUnique_param_unique hdefsUnique hblk (index_usize_val hblkR) hrawPar).2
            insR (List.mem_of_getElem? (index_usize_val hinstrR))
            (instr_defs_subset_verifierDestinations hdefsR raw hvalRMem))
      have hnodeEq : nodeV.val = (d.def_node.val[v.val]'hvLt).val := hnodeV.trans hdnV.symm
      rcases hrawCase with ⟨hsame, _⟩ | ⟨_, h1, h2, h3, h4, h5, h6, h7, h8⟩
      · exact hdomVtoB.1 (hnodeEq.symm.trans ((congrArg UScalar.val hsame).symm.trans hdnRaw))
      · exact hdomStrictCycle hdomVtoB.1 hdomVtoB.2
          (Or.inr ⟨by simpa [hdnRaw] using h1, by simpa [hdnRaw] using h2,
            by simpa [hnodeEq] using h3, by simpa [hnodeEq] using h4,
            by simpa [hdnRaw] using h5, by simpa [hnodeEq] using h6,
            by simpa [hdnRaw, hnodeEq] using h7, by simpa [hdnRaw, hnodeEq] using h8⟩)
    step_instr := by
      intro b pos blk ins v raw hblk hins ⟨blkR, hblkR, _, hnumCur⟩
        ⟨bv, pv, blkv, dsts, args, hblkv, hinsv, hdv, hav⟩
        ⟨blkA, hblkA, hpos1Le, hvLt, hmarked, hcaseA⟩
      cases Option.some.inj (hblkR.symm.trans hblk)
      cases Option.some.inj (hblkA.symm.trans hblk)
      have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
      have hplt : pos < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
      have hblkEq : f.blocks.val[b]'hblt = blk :=
        Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hblk)
      have hinsEq : blk.instrs.val[pos]'hplt = ins :=
        Option.some.inj ((List.getElem?_eq_getElem hplt).symm.trans hins)
      have hpLt : v.val < d.def_pos.val.length := hdefs.1 ▸ hvLt
      have hsiteV := hdefs.2 v.val _ _ (List.getElem?_eq_getElem hvLt) (List.getElem?_eq_getElem hpLt) hmarked
      obtain ⟨hdnV, hdpV⟩ := hboxSitePin hblkv hinsv hdv hav hsiteV
      by_cases hvIn : v ∈ verifierDestinations ins
      · exact Or.inl hvIn
      · right
        -- Step 1: Prove `avail b pos v`
        have havPrev : ∃ blk', f.blocks.val[b]? = some blk' ∧ pos ≤ blk'.instrs.val.length ∧
            ∃ (hv : v.val < d.def_node.val.length),
              let dn := d.def_node.val[v.val]
              dn ≠ ssa.verify.NONE ∧
              ((dn.val = blockBase f b + segOffset blk'.instrs.val pos ∧
                  ∃ hp : v.val < d.def_pos.val.length, d.def_pos.val[v.val].val < (pos : Int)) ∨
               (dn.val ≠ blockBase f b + segOffset blk'.instrs.val pos ∧
                  InDomInterval d dn.val (blockBase f b + segOffset blk'.instrs.val pos))) := by
          refine ⟨blk, hblk, Nat.le_of_lt hplt, hvLt, hmarked, ?_⟩
          rw [segOffset_succ hplt, hinsEq] at hcaseA
          unfold segEdgeCount at hcaseA
          cases hedge : (edgeOf ins).isSome with
          | false =>
            simp only [hedge, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcaseA
            rcases hcaseA with ⟨hdnEq, hp', hltPos1⟩ | hcross
            · left
              refine ⟨hdnEq, hp', ?_⟩
              have hnePos : pv ≠ pos := by
                intro hpEq; subst hpEq
                have hbEq : bv = b := blockBase_add_segOffset_lt_next hblkv hblk
                  (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hinsv).1) (Nat.le_of_lt hplt)
                  (hdnV.symm.trans hdnEq)
                subst hbEq
                cases Option.some.inj (hblkv.symm.trans hblk)
                cases Option.some.inj (hinsv.symm.trans hins)
                exact hvIn (by simp [verifierDestinations, hdv])
              omega
            · exact Or.inr hcross
          | true =>
            simp only [hedge, ↓reduceIte] at hcaseA
            -- `segOffset (pos + 1) = segOffset pos + 1`. Since `v` is `.FloatBox` (no edge),
            -- `dn` cannot equal `cur + 1` with `pv < pos + 1`!
            have hdnNeNext : (d.def_node.val[v.val]'hvLt).val ≠ blockBase f b + (segOffset blk.instrs.val pos + 1) := by
              intro hEq
              have hbEq : bv = b := blockBase_add_segOffset_lt_next hblkv hblk
                (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hinsv).1) hpos1Le
                (by rw [segOffset_succ hplt, hinsEq]; unfold segEdgeCount; rw [hedge]; simp; exact hdnV.symm.trans hEq)
              subst hbEq
              cases Option.some.inj (hblkv.symm.trans hblk)
              have hsegEq : segOffset blk.instrs.val pv = segOffset blk.instrs.val pos + 1 := by omega
              rcases hcaseA with ⟨_, _, hltPos1⟩ | ⟨hne, _⟩
              · have hpvLe : pv ≤ pos := by omega
                have hmono := segOffset_mono (instrs := blk.instrs.val) hpvLe
                omega
              · exact hne hEq
            have hinNext : InDomInterval d (d.def_node.val[v.val]'hvLt).val
                (blockBase f b + (segOffset blk.instrs.val pos + 1)) := by
              rcases hcaseA with ⟨hEq, _⟩ | ⟨_, hin⟩
              · exact False.elim (hdnNeNext hEq)
              · exact hin
            have hltOff : segOffset blk.instrs.val pos < segOffset blk.instrs.val blk.instrs.val.length := by
              have h1 := segOffset_succ hplt
              have h2 := segOffset_mono (instrs := blk.instrs.val) (by omega : pos + 1 ≤ blk.instrs.val.length)
              rw [hinsEq] at h1; simp only [segEdgeCount, hedge, ↓reduceIte] at h1; omega
            have hse := hbs.intra_edge b hblt (segOffset blk.instrs.val pos) (by simpa [hblkEq] using hltOff)
            have hinCur : InDomInterval d (d.def_node.val[v.val]'hvLt).val
                (blockBase f b + segOffset blk.instrs.val pos) :=
              hclosed.predecessor (by simpa [Nat.add_assoc] using hse) hnumCur hdnNeNext hinNext
            by_cases hcurEq : (d.def_node.val[v.val]'hvLt).val = blockBase f b + segOffset blk.instrs.val pos
            · left
              refine ⟨hcurEq, hpLt, ?_⟩
              have hbEq : bv = b := blockBase_add_segOffset_lt_next hblkv hblk
                (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hinsv).1) (Nat.le_of_lt hplt)
                (hdnV.symm.trans hcurEq)
              subst hbEq
              cases Option.some.inj (hblkv.symm.trans hblk)
              have hsegEq : segOffset blk.instrs.val pv = segOffset blk.instrs.val pos := by omega
              have hpvLtPos : pv < pos := by
                by_contra hge
                have hposLe : pos ≤ pv := Nat.le_of_not_lt hge
                rcases Nat.eq_or_lt_of_le hposLe with rfl | hgt
                · cases Option.some.inj (hinsv.symm.trans hins)
                  exact hvIn (by simp [verifierDestinations, hdv])
                · have h1 := segOffset_succ hplt
                  have h2 := segOffset_mono (instrs := blk.instrs.val) (by omega : pos + 1 ≤ pv)
                  rw [hinsEq] at h1; unfold segEdgeCount at h1; rw [hedge] at h1; simp at h1; omega
              omega
            · exact Or.inr ⟨hcurEq, hinCur⟩
        refine ⟨havPrev, ?_⟩
        -- Step 2: Prove `raw ∉ verifierDestinations ins`!
        intro hrawIn
        obtain ⟨nodeV, pvU, hnodeV, hpvU, hrawLt, hrawMarked, hrawCase⟩ := hboxRawUse hblkv hinsv hdv hav
        have hrawPLt : raw.val < d.def_pos.val.length := hdefs.1 ▸ hrawLt
        have hsiteRaw := hdefs.2 raw.val _ _ (List.getElem?_eq_getElem hrawLt) (List.getElem?_eq_getElem hrawPLt) hrawMarked
        have hnodeEq : nodeV.val = (d.def_node.val[v.val]'hvLt).val := hnodeV.trans hdnV.symm
        cases hsiteRaw with
        | parameter bR blkR hblkR _ hvalR _ =>
          obtain ⟨valR, hvalRMem, hvalREq⟩ := hvalR
          have hEqR : valR = raw := UScalar.eq_of_val_eq hvalREq
          subst valR
          exact (defsUnique_param_unique hdefsUnique (index_usize_val hblkR) hblk hvalRMem).2
            ins (List.mem_of_getElem? hins) hrawIn
        | destination bR iR blkR insR baseR segR valuesR hblkR hinstrR hbaseR hsegR hdefsR hvalR hposR =>
          obtain ⟨valR, hvalRMem, hvalREq⟩ := hvalR
          have hEqR : valR = raw := UScalar.eq_of_val_eq hvalREq
          subst valR
          have hbRAt := index_usize_val hblkR
          have hiRAt := index_usize_val hinstrR
          obtain ⟨hbREq, hiREq⟩ := defsUnique_instr_unique hdefsUnique hbRAt hiRAt hblk hins
            (instr_defs_subset_verifierDestinations hdefsR raw hvalRMem) hrawIn
          have hbRLt : bR.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hbRAt).1
          have hiRLt : iR.val < blkR.instrs.val.length := (List.getElem?_eq_some_iff.mp hiRAt).1
          cases Option.some.inj ((hbREq ▸ hbRAt).symm.trans hblk)
          cases Option.some.inj ((hiREq ▸ hiRAt).symm.trans hins)
          have hbaseRVal : baseR.val = blockBase f b := by
            have h1 := index_usize_val hbaseR
            have h2 := hbs.base_val bR.val hbRLt
            have h3 := List.getElem?_eq_getElem (by rw [hbs.base_len]; exact hbRLt : bR.val < g.base.val.length)
            rw [h1] at h3; cases Option.some.inj h3; rw [h2, hbREq]
          have hsegRVal : segR.val = segOffset blk.instrs.val pos := by
            have hblkREq : f.blocks.val[bR.val]'hbRLt = blk :=
              Option.some.inj ((List.getElem?_eq_getElem hbRLt).symm.trans hbRAt)
            have h1 := hbs.seg_of_val bR iR hbRLt (by simpa [hblkREq] using hiRLt) segR hsegR
            simpa [hblkREq, hiREq] using h1
          -- Extract `InDomInterval d (def_node[v]) (def_node[raw])` vs `InDomInterval d (def_node[raw]) (def_node[v])`!
          rcases hposR with ⟨_, haddR, hdpEq⟩ | ⟨tgtR, curR, heSome, haddR, haddR1, _⟩
          · -- `raw` defined at `(cur, pos)`!
            have hdnRaw : (d.def_node.val[raw.val]'hrawLt).val = blockBase f b + segOffset blk.instrs.val pos := by
              rw [u32_add_val haddR, hbaseRVal, hsegRVal]
            have hdpRaw : (d.def_pos.val[raw.val]'hrawPLt).val = (pos : Int) := by
              have hlt32 : iR.val < 2 ^ 32 := by have := hblkInstrLt32 hblk; omega
              rw [hdpEq, i64_hcast_usize_val iR hlt32, hiREq]
            obtain ⟨blkP, hblkP, _, hvLtP, _, hcaseP⟩ := havPrev
            cases Option.some.inj (hblkP.symm.trans hblk)
            rcases hcaseP with ⟨hEqP, _, hltP⟩ | ⟨hNeP, hInP⟩
            · rcases hrawCase with ⟨hEqR, _, hltR⟩ | ⟨hNeR, _⟩
              · have hpvLt32 : pv < 2 ^ 32 := by
                  have := hblkInstrLt32 hblkv; have := (List.getElem?_eq_some_iff.mp hinsv).1; omega
                rw [i64_hcast_usize_val pvU (hpvU ▸ hpvLt32), hpvU, hdpRaw] at hltR
                omega
              · exact hNeR (UScalar.eq_of_val_eq (hdnRaw.trans (hEqP.symm.trans hnodeEq.symm)))
            · rcases hrawCase with ⟨hEqR, _⟩ | ⟨_, h1, h2, h3, h4, h5, h6, h7, h8⟩
              · exact hNeP (hnodeEq.symm.trans ((congrArg UScalar.val hEqR).symm.trans hdnRaw))
              · exact hdomStrictCycle hNeP hInP
                  (Or.inr ⟨by simpa [hdnRaw] using h1, by simpa [hdnRaw] using h2,
                    by simpa [hnodeEq] using h3, by simpa [hnodeEq] using h4,
                    by simpa [hdnRaw] using h5, by simpa [hnodeEq] using h6,
                    by simpa [hdnRaw, hnodeEq] using h7, by simpa [hdnRaw, hnodeEq] using h8⟩)
          · -- `raw` defined at `(cur + 1, -1)` because `edgeOf ins = some tgtR`!
            have hedgeT : (edgeOf ins).isSome = true := by
              rw [instr_edge_eq] at heSome
              have hEq := Result.ok_injective heSome
              rw [hEq]; rfl
            have hdnRaw : (d.def_node.val[raw.val]'hrawLt).val =
                blockBase f b + segOffset blk.instrs.val (pos + 1) := by
              rw [u32_add_val haddR1, u32_add_val haddR, hbaseRVal, hsegRVal, segOffset_succ hplt, hinsEq]
              unfold segEdgeCount; rw [hedgeT]; simp [Nat.add_assoc]
            have hdnVNeNext : (d.def_node.val[v.val]'hvLt).val ≠
                blockBase f b + segOffset blk.instrs.val (pos + 1) := by
              intro hEq
              have hbEq : bv = b := blockBase_add_segOffset_lt_next hblkv hblk
                (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hinsv).1) hpos1Le (hdnV.symm.trans hEq)
              subst hbEq
              cases Option.some.inj (hblkv.symm.trans hblk)
              rcases hcaseA with ⟨_, _, hltPos1⟩ | ⟨hne, _⟩
              · have h1 := segOffset_succ hplt
                have h2 := segOffset_mono (instrs := blk.instrs.val) (by omega : pv ≤ pos)
                rw [hinsEq] at h1; unfold segEdgeCount at h1; rw [hedgeT] at h1; simp at h1; omega
              · exact hne hEq
            have hInNext : InDomInterval d (d.def_node.val[v.val]'hvLt).val
                (blockBase f b + segOffset blk.instrs.val (pos + 1)) := by
              rcases hcaseA with ⟨hEq, _⟩ | ⟨_, hin⟩
              · exact False.elim (hdnVNeNext hEq)
              · exact hin
            rcases hrawCase with ⟨hEqR, _⟩ | ⟨_, h1, h2, h3, h4, h5, h6, h7, h8⟩
            · exact hdnVNeNext (hnodeEq.symm.trans ((congrArg UScalar.val hEqR).symm.trans hdnRaw))
            · exact hdomStrictCycle hdnVNeNext hInNext
                (Or.inr ⟨by simpa [hdnRaw] using h1, by simpa [hdnRaw] using h2,
                  by simpa [hnodeEq] using h3, by simpa [hnodeEq] using h4,
                  by simpa [hdnRaw] using h5, by simpa [hnodeEq] using h6,
                  by simpa [hdnRaw, hnodeEq] using h7, by simpa [hdnRaw, hnodeEq] using h8⟩)
    step_jump := by
      intro b blk dst dstBlk args v raw hblk hedge hdst ⟨blkR, hblkR, _, hnumB⟩
        ⟨bv, pv, blkv, dsts, argsB, hblkv, hinsv, hdv, hav⟩
        ⟨dstBlk', hdst', _, hvLt, hmarked, hcaseDst⟩
      cases Option.some.inj (hblkR.symm.trans hblk)
      cases Option.some.inj (hdst'.symm.trans hdst)
      have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
      have hdstLt : dst.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hdst).1
      have hblkEq : f.blocks.val[b]'hblt = blk :=
        Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hblk)
      have hpLt : v.val < d.def_pos.val.length := hdefs.1 ▸ hvLt
      have hsiteV := hdefs.2 v.val _ _ (List.getElem?_eq_getElem hvLt) (List.getElem?_eq_getElem hpLt) hmarked
      obtain ⟨hdnV, hdpV⟩ := hboxSitePin hblkv hinsv hdv hav hsiteV
      rw [segOffset_zero, Nat.add_zero] at hcaseDst
      have ⟨hneDst, hinDst⟩ : (d.def_node.val[v.val]'hvLt).val ≠ blockBase f dst.val ∧
          InDomInterval d (d.def_node.val[v.val]'hvLt).val (blockBase f dst.val) := by
        rcases hcaseDst with ⟨_, _, hlt0⟩ | hcross
        · omega
        · exact hcross
      have hse := hbs.term_edge b hblt dst (by rw [hblkEq]; exact termTargets_of_termJumpEdge hedge) hdstLt
      have hinB : InDomInterval d (d.def_node.val[v.val]'hvLt).val
          (blockBase f b + segOffset blk.instrs.val blk.instrs.val.length) :=
        hclosed.predecessor (by simpa [hblkEq] using hse) hnumB hneDst hinDst
      refine ⟨blk, hblk, Nat.le_refl _, hvLt, hmarked, ?_⟩
      by_cases hEqB : (d.def_node.val[v.val]'hvLt).val =
          blockBase f b + segOffset blk.instrs.val blk.instrs.val.length
      · left
        refine ⟨hEqB, hpLt, ?_⟩
        have hbEq : bv = b := blockBase_add_segOffset_lt_next hblkv hblk
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hinsv).1) (Nat.le_refl _) (hdnV.symm.trans hEqB)
        subst hbEq
        cases Option.some.inj (hblkv.symm.trans hblk)
        have hpvLt : pv < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hinsv).1
        omega
      · exact Or.inr ⟨hEqB, hinB⟩
    step_fail := by
      intro b pos blk ins fb fbBlk v raw hblk hins hfail hfb ⟨blkR, hblkR, _, hnumB⟩
        ⟨bv, pv, blkv, dsts, argsB, hblkv, hinsv, hdv, hav⟩
        ⟨fbBlk', hfb', _, hvLt, hmarked, hcaseFb⟩
      cases Option.some.inj (hblkR.symm.trans hblk)
      cases Option.some.inj (hfb'.symm.trans hfb)
      have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
      have hplt : pos < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
      have hfbLt : fb.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hfb).1
      have hblkEq : f.blocks.val[b]'hblt = blk :=
        Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hblk)
      have hinsEq : blk.instrs.val[pos]'hplt = ins :=
        Option.some.inj ((List.getElem?_eq_getElem hplt).symm.trans hins)
      have hpLt : v.val < d.def_pos.val.length := hdefs.1 ▸ hvLt
      have hsiteV := hdefs.2 v.val _ _ (List.getElem?_eq_getElem hvLt) (List.getElem?_eq_getElem hpLt) hmarked
      obtain ⟨hdnV, hdpV⟩ := hboxSitePin hblkv hinsv hdv hav hsiteV
      rw [segOffset_zero, Nat.add_zero] at hcaseFb
      have ⟨hneFb, hinFb⟩ : (d.def_node.val[v.val]'hvLt).val ≠ blockBase f fb.val ∧
          InDomInterval d (d.def_node.val[v.val]'hvLt).val (blockBase f fb.val) := by
        rcases hcaseFb with ⟨_, _, hlt0⟩ | hcross
        · omega
        · exact hcross
      have hedgeFb := edgeOf_of_instrFailBlock hfail
      have hse := hbs.fail_edge b hblt pos (by simpa [hblkEq] using hplt) fb
        (by simpa [hblkEq, hinsEq] using hedgeFb) hfbLt
      have hinB : InDomInterval d (d.def_node.val[v.val]'hvLt).val
          (blockBase f b + segOffset blk.instrs.val pos) :=
        hclosed.predecessor (by simpa [hblkEq] using hse) hnumB hneFb hinFb
      refine ⟨blk, hblk, Nat.le_of_lt hplt, hvLt, hmarked, ?_⟩
      by_cases hEqB : (d.def_node.val[v.val]'hvLt).val = blockBase f b + segOffset blk.instrs.val pos
      · left
        refine ⟨hEqB, hpLt, ?_⟩
        have hbEq : bv = b := blockBase_add_segOffset_lt_next hblkv hblk
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hinsv).1) (Nat.le_of_lt hplt) (hdnV.symm.trans hEqB)
        subst hbEq
        cases Option.some.inj (hblkv.symm.trans hblk)
        have hsegEq : segOffset blk.instrs.val pv = segOffset blk.instrs.val pos := by omega
        have hpvLtPos : pv < pos := by
          by_contra hge
          have hposLe : pos ≤ pv := Nat.le_of_not_lt hge
          rcases Nat.eq_or_lt_of_le hposLe with rfl | hgt
          · cases Option.some.inj (hinsv.symm.trans hins)
            simp [Bsm.InstrFailBlock] at hfail
          · have h1 := segOffset_succ hplt
            have h2 := segOffset_mono (instrs := blk.instrs.val) (by omega : pos + 1 ≤ pv)
            rw [hinsEq] at h1; simp only [segEdgeCount, hedgeFb, Option.isSome_some, ↓reduceIte] at h1; omega
        omega
      · exact Or.inr ⟨hEqB, hinB⟩
    term_arg_avail := by
      intro b blk dst args v _ hblk hedge _ hvIn _
      have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
      obtain ⟨bU, hbU⟩ := usize_of_lt_blocks hblt
      have hblkEq : f.blocks.val[bU.val]'(hbU ▸ hblt) = blk :=
        Option.some.inj ((List.getElem?_eq_getElem (hbU ▸ hblt)).symm.trans (hbU ▸ hblk))
      obtain ⟨uses, node, hused, hnode, hchecks⟩ := (hall bU (hbU ▸ hblt)).1
      have hnodeVal : node.val = blockBase f b + segOffset blk.instrs.val blk.instrs.val.length := by
        have h1 := hbs.term_node_val bU (hbU ▸ hblt) node hnode
        rw [hblkEq, hbU] at h1; exact h1
      have hvMem : v ∈ uses.val := term_uses_mem_of_jumpEdge hedge (hblkEq ▸ hused) v hvIn
      obtain ⟨hvLt, hmarked, hlocal | hcross⟩ := hchecks v hvMem
      · obtain ⟨hsame, hpLt, hltLen⟩ := hlocal
        have hlenLt32 : blk.instrs.val.length < 2 ^ 32 := hblkInstrLt32 hblk
        have hlenCast : (UScalar.hcast .I64 (alloc.vec.Vec.len (f.blocks.val[bU.val]'(hbU ▸ hblt)).instrs) : Std.I64).val =
            (blk.instrs.val.length : Int) := by
          rw [hblkEq]
          exact i64_hcast_usize_val blk.instrs.len (by simpa using hlenLt32)
        rw [hlenCast] at hltLen
        exact ⟨blk, hblk, Nat.le_refl _, hvLt, hmarked,
          Or.inl ⟨(congrArg UScalar.val hsame).trans hnodeVal, hpLt, hltLen⟩⟩
      · obtain ⟨hne, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcross
        have hneVal : (d.def_node.val[v.val]'hvLt).val ≠
            blockBase f b + segOffset blk.instrs.val blk.instrs.val.length := fun h =>
          hne (UScalar.eq_of_val_eq (h.trans hnodeVal.symm))
        exact ⟨blk, hblk, Nat.le_refl _, hvLt, hmarked,
          Or.inr ⟨hneVal, Or.inr ⟨h1, h2, by simpa [hnodeVal] using h3, by simpa [hnodeVal] using h4,
            h5, by simpa [hnodeVal] using h6, by simpa [hnodeVal] using h7, by simpa [hnodeVal] using h8⟩⟩⟩
  }

end VerifyBridge

/-- Every definition the verifier records in an accepted function is a slot of
`val_types` (`BeamcProofs.Opt.Extracted.VerifyBounds.verify_code_value_bounds`). -/
theorem verified_definitions_in_bounds {f : ssa.SsaFunction}
    (hverify : ssa.verify.verify_code f = ok 0#u8) :
    ∀ v ∈ f.blocks.val.flatMap verifierBlockDefinitions, v.val < f.val_types.val.length := by
  intro v hv
  obtain ⟨blk, hblk, hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨params, instrs, _⟩ := BeamcProofs.Opt.Extracted.VerifyBounds.verify_code_value_bounds hverify blk hblk
  simp only [verifierBlockDefinitions, List.mem_append] at hv
  rcases hv with hp | hi
  · exact params v hp
  · obtain ⟨ins, hins, hd⟩ := List.mem_flatMap.mp hi
    exact (instrs ins hins).1 v (by cases ins <;> exact hd)

/-- Every operand read by an accepted function is a slot of `val_types`. -/
theorem verified_operands_in_bounds {f : ssa.SsaFunction}
    (hverify : ssa.verify.verify_code f = ok 0#u8) :
    ∀ b ∈ f.blocks.val,
      (∀ ins ∈ b.instrs.val, ∀ u ∈ allInstrOperands ins, u.val < f.val_types.val.length) ∧
      (∀ u ∈ allTermOperands b.term, u.val < f.val_types.val.length) := by
  intro b hb
  obtain ⟨_, instrs, term⟩ := BeamcProofs.Opt.Extracted.VerifyBounds.verify_code_value_bounds hverify b hb
  refine ⟨fun ins hins u hu => (instrs ins hins).2 u (by cases ins <;> exact hu), fun u hu => term u ?_⟩
  cases htm : b.term <;> rw [htm] at hu <;> exact hu

end BeamcProofs.Opt.Extracted.Unbox

namespace BeamcProofs.Opt.FullPassSound

open Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Opt.Extracted.Unbox
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions)

/-- **Verified-Entry `opt.unbox.unbox_floats` Production Stage (`ProductionOptStage.ofUnboxFloatsVerified`):**
Direct zero-callback lift from `opt.unbox.unbox_floats`, `CoreToFullSsa.program`, and
`ssa.verify.verify_code f = ok 0#u8` (discharging `BoxReuseDom` automatically via
`BoxReuseDom.ofVerifyCode`, matching `ProductionOptStage.ofBsmVerified`). -/
theorem ProductionOptStage.ofUnboxFloatsVerified {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts updated : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : FullSsa.Program}
    (run : opt.unbox.unbox_floats p fi facts = ok (count, q, updated))
    (hsrc : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) p external = some source)
    (htgt : BeamcProofs.Opt.Extracted.CoreToFullSsa.program (funIndex := none) q external = some target)
    (idMatchesIndex : ∀ (i : Nat) (f : ssa.SsaFunction), p.functions.val[i]? = some f → f.id.val = i)
    (entryParamLenEq : ∀ f eb, p.functions.val[fi.val]? = some f →
      f.blocks.val[0]? = some eb → f.param_types.val.length = eb.params.val.length)
    (exportArityFi : ∀ m n a id, (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) p).exportId m n a = some id →
      id.val = fi.val → ∀ f, p.functions.val[fi.val]? = some f → a = f.param_types.val.length)
    (externalNoMod : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ n a pc, external f.mod_atom.val n a = .function pc → False)
    (valTypesBound : ∀ f, p.functions.val[fi.val]? = some f →
      f.val_types.val.length < 2 ^ 31)
    (defsUnique : ∀ f, p.functions.val[fi.val]? = some f →
      (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (hverify : ∀ f, p.functions.val[fi.val]? = some f → ssa.verify.verify_code f = ok 0#u8)
    (hinstrSumBound : ∀ f, p.functions.val[fi.val]? = some f →
      (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32) :
    ProductionOptStage contract source target :=
  ProductionOptStage.ofUnboxFloatsConcrete run hsrc htgt {
    idMatchesIndex, entryParamLenEq, exportArityFi, externalNoMod,
    blocksBound := fun f hf => BeamcProofs.Ssa.verify_code_blocks_bound (hverify f hf),
    instrsBound := fun f hf _b hb =>
      Nat.lt_of_le_of_lt
        (List.le_sum_of_mem (List.mem_map_of_mem (f := fun blk : ssa.SsaBlock => blk.instrs.val.length) hb))
        (hinstrSumBound f hf),
    valTypesBound, defsUnique
    defsInBounds := fun f hf => verified_definitions_in_bounds (hverify f hf)
    usesInBounds := fun f hf => verified_operands_in_bounds (hverify f hf)
    boxReuseDom := fun f hf =>
      ⟨BoxReuseDom.ofVerifyCode (hverify f hf) (hinstrSumBound f hf) (defsUnique f hf)⟩
  }

end BeamcProofs.Opt.FullPassSound
