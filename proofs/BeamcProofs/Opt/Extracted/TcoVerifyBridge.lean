/-
  Front A-26: Zero-Callback Concrete Bridge for `opt.tco.tco` on `CoreToFullSsa.program`

  Part 4 (`TcoVerifyBridge.lean`):
  Discharges `TcoDefBeforeUse f` automatically from `ssa.verify.verify_code f = ok 0#u8`
  (via `BeamcProofs.Ssa.verify_code_dom_sound`, `build_segments_sound`, `verify_struct`).
-/
import BeamcProofs.Opt.Extracted.TcoBridge
import BeamcProofs.Ssa.VerifyDom
import BeamcProofs.Ssa.VerifyBuildSegments

namespace BeamcProofs.Opt.Extracted.TcoConcrete

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa

/-! ### 1. Verifier use/def/edge list correspondence -/

private theorem u32_add_val (a b c : Std.U32) (h : a + b = ok c) : c.val = a.val + b.val := by
  have := UScalar.add_equiv a b
  rw [h] at this; simp at this; simpa using this.2.1

private theorem hcast_i64_val (i : Std.Usize) (hi : i.val < 2 ^ 32) :
    (UScalar.hcast .I64 i).val = (i.val : Int) := by
  rw [UScalar.hcast_val_eq]
  have h64 : IScalarTy.I64.numBits = 64 := rfl
  rw [h64]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem ofNat_usize_bound (n : Nat) (hn : n < 2 ^ 32) :
    n ≤ UScalar.cMax .Usize := by
  scalar_tac

private theorem list_clone_id (xs : List ssa.ValId) :
    List.clone (fun a : ssa.ValId => ok a) xs = ok ⟨xs, rfl⟩ := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    unfold List.clone at ih ⊢
    simp [List.mapM_with_length, ih, Functor.map]

private theorem listN_toList_fromList {α : Type} (xs : List α) :
    (Data.ListN.ListN.fromList xs).toList = xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [Data.ListN.ListN.fromList, Data.ListN.ListN.toList, ih]

private theorem extend_from_slice_val (v : alloc.vec.Vec ssa.ValId) (s : Slice ssa.ValId)
    {out : alloc.vec.Vec ssa.ValId}
    (h : alloc.vec.Vec.extend_from_slice ssa.ValId.Insts.CoreCloneClone v s = ok out) :
    out.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · have hcl : List.clone ssa.ValId.Insts.CoreCloneClone.clone s.val = ok ⟨s.val, rfl⟩ :=
      list_clone_id s.val
    rw [bind_tc_eq, hcl, bind_ok] at h
    have hout := Result.ok_injective h
    subst hout; simp [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from, Slice.val, listN_toList_fromList]
  · simp at h

private theorem instr_defs_subset_tco {ins : ssa.SsaInstr} {vals : alloc.vec.Vec ssa.ValId}
    (h : ssa.verify.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok vals) :
    ∀ v ∈ vals.val, v ∈ tcoInstrDests ins := by
  intro v hv
  cases ins <;> simp only [ssa.verify.instr_defs, tcoInstrDests] at h ⊢
  all_goals first
    | (have := Result.ok_injective h; subst this; simp [alloc.vec.Vec.new] at hv)
    | (have := push_ok _ _ _ h; rw [this] at hv; simpa [alloc.vec.Vec.new] using hv)
    | (have := extend_from_slice_val _ _ h; rw [this] at hv; simpa [alloc.vec.Vec.new] using hv)
    | (rw [bind_eq_ok] at h; obtain ⟨o1, h1, h2⟩ := h
       have hv1 := push_ok _ _ _ h1; have hv2 := push_ok _ _ _ h2
       rw [hv2, hv1] at hv; simpa [alloc.vec.Vec.new] using hv)

private theorem tcoInstrOperands_subset_uses {ins : ssa.SsaInstr} {uses : alloc.vec.Vec ssa.ValId}
    (h : ssa.verify.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses) :
    ∀ u ∈ tcoInstrOperands ins, u ∈ uses.val := by
  intro u hu
  cases ins <;> simp only [ssa.verify.instr_uses, tcoInstrOperands] at h hu
  all_goals solve
    | (simp at hu)
    | (have := push_ok _ _ _ h; rw [this]; simp [alloc.vec.Vec.new]; simp at hu; exact hu)
    | (have := extend_from_slice_val _ _ h; rw [this]; simp [alloc.vec.Vec.new, alloc.vec.Vec.deref, hu])
    | (rw [bind_eq_ok] at h; obtain ⟨o1, h1, h2⟩ := h
       have hv1 := push_ok _ _ _ h1; have hv2 := push_ok _ _ _ h2
       rw [hv2, hv1]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
       rcases hu with rfl | rfl <;> simp [alloc.vec.Vec.new])
    | (rw [bind_eq_ok] at h; obtain ⟨o1, h1, h2⟩ := h
       have hv1 := push_ok _ _ _ h1; have hv2 := extend_from_slice_val _ _ h2
       rw [hv2, hv1]; simp only [List.mem_cons] at hu
       rcases hu with rfl | hmem <;> simp [alloc.vec.Vec.new, alloc.vec.Vec.deref, *])
    | (rw [bind_eq_ok] at h; obtain ⟨o1, h1, h⟩ := h
       rw [bind_eq_ok] at h; obtain ⟨o2, h2, h3⟩ := h
       have hv1 := push_ok _ _ _ h1; have hv2 := push_ok _ _ _ h2
       have hv3 := extend_from_slice_val _ _ h3
       rw [hv3, hv2, hv1]; simp only [List.mem_cons] at hu
       rcases hu with rfl | rfl | hmem <;> simp [alloc.vec.Vec.new, alloc.vec.Vec.deref, *])

private theorem tcoTermOperands_subset_uses {tm : ssa.SsaTerm} {uses : alloc.vec.Vec ssa.ValId}
    (h : ssa.verify.term_uses tm (alloc.vec.Vec.new ssa.ValId) = ok uses) :
    ∀ u ∈ tcoTermOperands tm, u ∈ uses.val := by
  intro u hu
  cases tm <;> simp only [ssa.verify.term_uses, tcoTermOperands] at h hu
  all_goals solve
    | (simp at hu)
    | (have := extend_from_slice_val _ _ h; rw [this]; simp [alloc.vec.Vec.new, alloc.vec.Vec.deref, hu])
    | (rw [bind_eq_ok] at h; obtain ⟨o1, h1, h2⟩ := h
       have hv1 := push_ok _ _ _ h1; have hv2 := extend_from_slice_val _ _ h2
       rw [hv2, hv1]; simp only [List.mem_cons] at hu
       rcases hu with rfl | hmem <;> simp [alloc.vec.Vec.new, alloc.vec.Vec.deref, *])
    | (rw [bind_eq_ok] at h; obtain ⟨o1, h1, h⟩ := h
       rw [bind_eq_ok] at h; obtain ⟨o2, h2, h3⟩ := h
       have hv1 := push_ok _ _ _ h1; have hv2 := push_ok _ _ _ h2
       have hv3 := extend_from_slice_val _ _ h3
       rw [hv3, hv2, hv1]; simp only [List.mem_cons] at hu
       rcases hu with rfl | rfl | hmem <;> simp [alloc.vec.Vec.new, alloc.vec.Vec.deref, *])
    | (rw [bind_eq_ok] at h; obtain ⟨o1, h1, h⟩ := h
       rw [bind_eq_ok] at h; obtain ⟨o2, h2, h3⟩ := h
       have hv1 := push_ok _ _ _ h1; have hv2 := extend_from_slice_val _ _ h2
       have hv3 := extend_from_slice_val _ _ h3
       rw [hv3, hv2, hv1]; simp only [List.mem_cons, List.mem_append] at hu
       rcases hu with (rfl | hmem) | hmem <;> simp [alloc.vec.Vec.new, alloc.vec.Vec.deref, *])

private theorem tcoInstrFail_edgeOf {ins : ssa.SsaInstr} {fb : ssa.BlockId}
    (h : TcoInstrFail ins fb) : edgeOf ins = some fb := by
  cases ins with
  | UnboxI64 _ _ f | IntDiv _ _ _ f | IntRem _ _ _ f =>
    simp [TcoInstrFail] at h; subst h; rfl
  | Add _ _ _ f | Sub _ _ _ f | Mul _ _ _ f | Prim _ _ _ f =>
    cases f with
    | none => simp [TcoInstrFail] at h
    | some fb0 => simp [TcoInstrFail] at h; subst h; rfl
  | _ => simp [TcoInstrFail] at h

private theorem tcoTermJump_target {tm : ssa.SsaTerm} {dst : ssa.BlockId} {args : List ssa.ValId}
    (h : TcoTermJump tm dst args) : dst ∈ termTargets tm := by
  cases tm with
  | Jump d _ => simp [TcoTermJump] at h; simp [termTargets, h.1]
  | Branch _ t _ e _ =>
    simp [TcoTermJump] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [termTargets]
  | _ => simp [TcoTermJump] at h

/-! ### 2. `TcoDefBeforeUse.ofVerifyCode` -/

/-- Automatically constructs `TcoDefBeforeUse f` directly from `ssa.verify.verify_code f = ok 0#u8`
and the `U32` total-instruction bound (`∑ blk.instrs.length < 2^32`). -/
noncomputable def TcoDefBeforeUse.ofVerifyCode {f : ssa.SsaFunction}
    (hverify : ssa.verify.verify_code f = ok 0#u8)
    (hinstrBound : (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32) :
    TcoDefBeforeUse f := by
  have hdomEx := verify_code_dom_sound f hverify
  let g := Classical.choose hdomEx
  have h1 := Classical.choose_spec hdomEx
  let defs := Classical.choose h1
  have h2 := Classical.choose_spec h1
  let d := Classical.choose h2
  have h3 := Classical.choose_spec h2
  let idom := Classical.choose h3
  have h4 := Classical.choose_spec h3
  let s := Classical.choose h4
  have h5 := Classical.choose_spec h4
  let limit := Classical.choose h5
  have hdom := Classical.choose_spec h5
  have hg : ssa.verify.build_segments f = ok g := hdom.1
  have hclosed : DomIntervalsClosed g d := hdom.2.2.2.2.2.2.1
  have hall : AllUsesOK f g d := hdom.2.2.2.2.2.2.2.1
  have hdefs : DefTableSound { node := d.def_node, pos := d.def_pos } (SsaDefSite f g) :=
    hdom.2.2.2.2.2.2.2.2
  have hbs : BuildSegmentsSpec f g := build_segments_sound hinstrBound hg
  have hstruct : StructOK f := verify_struct f hverify
  have hblkInstrLt32 : ∀ {b : Nat} {blk : ssa.SsaBlock}, f.blocks.val[b]? = some blk →
      blk.instrs.val.length < 2 ^ 32 := by
    intro b blk hblk
    have hle : blk.instrs.val.length ≤ (f.blocks.val.map (fun bl => bl.instrs.val.length)).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨blk, List.mem_of_getElem? hblk, rfl⟩)
    omega
  -- Helper: extract block & position from `SsaDefSite f g v.val dn dp`
  have hsiteInfo : ∀ {v : ssa.ValId} {dn : Std.U32} {dp : Std.I64},
      SsaDefSite f g v.val dn dp →
      (∃ b blk, f.blocks.val[b]? = some blk ∧ dn.val = blockBase f b ∧ dp.val = -1 ∧ v ∈ blk.params.val) ∨
      (∃ b i blk ins, f.blocks.val[b]? = some blk ∧ blk.instrs.val[i]? = some ins ∧
        v ∈ tcoInstrDests ins ∧
        ((edgeOf ins = none ∧ dn.val = blockBase f b + segOffset blk.instrs.val i ∧ dp.val = (i : Int)) ∨
         (∃ t, edgeOf ins = some t ∧ dn.val = blockBase f b + segOffset blk.instrs.val i + 1 ∧ dp.val = -1))) := by
    intro v dn dp hsite
    cases hsite with
    | parameter b blk hblk hbase hval hpos =>
      obtain ⟨hblt, hblkEq⟩ := vidx_ok _ _ _ hblk
      obtain ⟨_, hbaseEq⟩ := vidx_ok _ _ _ hbase
      have hbv := hbs.base_val b.val hblt
      obtain ⟨val, hvalMem, hvalEq⟩ := hval
      have hvEq : val = v := UScalar.eq_of_val_eq hvalEq
      cases hvEq
      exact .inl ⟨b.val, blk, by rw [List.getElem?_eq_getElem hblt, ← hblkEq],
        by rw [hbaseEq, hbv], by rw [hpos]; rfl, hvalMem⟩
    | destination b i blk ins base seg values hblk hins hbase hseg hdefsOk hval hdefPos =>
      obtain ⟨hblt, hblkEq⟩ := vidx_ok _ _ _ hblk
      obtain ⟨hilt, hinsEq⟩ := vidx_ok _ _ _ hins
      obtain ⟨_, hbaseEq⟩ := vidx_ok _ _ _ hbase
      have hbv := hbs.base_val b.val hblt
      have hsegV := hbs.seg_of_val b i hblt (by rw [← hblkEq]; exact hilt) seg hseg
      obtain ⟨val, hvalMem, hvalEq⟩ := hval
      have hvEq : val = v := UScalar.eq_of_val_eq hvalEq
      cases hvEq
      have hvDest : v ∈ tcoInstrDests ins := instr_defs_subset_tco hdefsOk v hvalMem
      refine .inr ⟨b.val, i.val, blk, ins, by rw [List.getElem?_eq_getElem hblt, ← hblkEq],
        by rw [List.getElem?_eq_getElem hilt, ← hinsEq], hvDest, ?_⟩
      rcases hdefPos with ⟨hedge, hadd, hpos⟩ | ⟨t, cur, hedge, hadd1, hadd2, hpos⟩
      · rw [instr_edge_eq] at hedge
        have hedgeNone : edgeOf ins = none := Result.ok_injective hedge
        have hdnVal : dn.val = base.val + seg.val := u32_add_val _ _ _ hadd
        have hdpVal : dp.val = (i.val : Int) := by
          have hi32 : i.val < 2 ^ 32 := by
            have := hblkInstrLt32 (by rw [List.getElem?_eq_getElem hblt, ← hblkEq]); omega
          rw [hpos]
          exact hcast_i64_val i hi32
        exact .inl ⟨hedgeNone, by rw [hdnVal, hbaseEq, hbv, hsegV, ← hblkEq], hdpVal⟩
      · rw [instr_edge_eq] at hedge
        have hedgeSome : edgeOf ins = some t := Result.ok_injective hedge
        have hcurVal : cur.val = base.val + seg.val := u32_add_val _ _ _ hadd1
        have hdnVal : dn.val = cur.val + 1 := u32_add_val _ _ _ hadd2
        exact .inr ⟨t, hedgeSome, by rw [hdnVal, hcurVal, hbaseEq, hbv, hsegV, ← hblkEq], by rw [hpos]; rfl⟩
  -- Helper: `def` predicate
  let P : Nat → Nat → ssa.ValId → Prop := fun b pos v =>
    ∀ blk, f.blocks.val[b]? = some blk →
      SegmentNumbered d (blockBase f b + segOffset blk.instrs.val pos) →
      ∃ (dn : Std.U32) (dp : Std.I64),
        SsaDefSite f g v.val dn dp ∧
        InDomInterval d dn.val (blockBase f b + segOffset blk.instrs.val pos) ∧
        (dn.val = blockBase f b + segOffset blk.instrs.val pos → dp.val < (pos : Int))
  -- Helper: `CheckedUse` → `∃ dn dp, SsaDefSite ∧ InDomInterval ∧ (dn = node → dp < pos)`
  have hcheckedToP : ∀ {v : ssa.ValId} {node : Std.U32} {pos : Nat} (hposLt : pos < 2 ^ 32),
      SegmentNumbered d node.val →
      CheckedUse d v node (UScalar.hcast .I64 (UScalar.ofNat pos (ofNat_usize_bound pos hposLt))) →
      ∃ (dn : Std.U32) (dp : Std.I64),
        SsaDefSite f g v.val dn dp ∧
        InDomInterval d dn.val node.val ∧
        (dn.val = node.val → dp.val < (pos : Int)) := by
    intro v node pos hposLt hnum hcu
    obtain ⟨hv, hneNone, hcases⟩ := hcu
    set dn := d.def_node.val[v.val]'hv
    have hp : v.val < d.def_pos.val.length := hdefs.1 ▸ hv
    set dp := d.def_pos.val[v.val]'hp
    have hsite := hdefs.2 v.val dn dp (List.getElem?_eq_getElem hv) (List.getElem?_eq_getElem hp) hneNone
    refine ⟨dn, dp, hsite, ?_, ?_⟩
    · rcases hcases with ⟨heq, _⟩ | ⟨_, hdp, hdq, hup, huq, hpre1, hpre2, hlt1, hlt2⟩
      · left; exact congrArg UScalar.val heq
      · right; exact ⟨hdp, hdq, hup, huq, hpre1, hpre2, hlt1, hlt2⟩
    · intro hdnEq
      rcases hcases with ⟨_, hp', hlt⟩ | ⟨hne, _, _, _, _, _, _, hlt1, _⟩
      · have hposCast : (UScalar.hcast .I64 (UScalar.ofNat pos (ofNat_usize_bound pos hposLt))).val = (pos : Int) := by
          simpa using hcast_i64_val (UScalar.ofNat pos (ofNat_usize_bound pos hposLt)) (by simpa using hposLt)
        rw [hposCast] at hlt; exact hlt
      · exact absurd (UScalar.eq_of_val_eq hdnEq) hne
  -- Helper: if `SsaDefSite` is in block `b` at segment `blockBase f b + segOffset blk.instrs.val pos`,
  -- then its `dp.val` is `< pos` whenever `pos` is the start of a segment OR `dp.val ≤ pos` in general
  have hsiteInSeg : ∀ {b pos : Nat} {blk : ssa.SsaBlock} {v : ssa.ValId} {dn : Std.U32} {dp : Std.I64},
      f.blocks.val[b]? = some blk →
      pos ≤ blk.instrs.val.length →
      SsaDefSite f g v.val dn dp →
      dn.val = blockBase f b + segOffset blk.instrs.val pos →
      (pos = 0 → dp.val < 0 → v ∈ blk.params.val) ∧
      (∀ (hk : pos < blk.instrs.val.length), edgeOf (blk.instrs.val[pos]'hk) ≠ none → dp.val < (pos : Int)) ∧
      (pos = blk.instrs.val.length → dp.val < (blk.instrs.val.length : Int)) := by
    intro b pos blk v dn dp hb hposLe hsite hdnEq
    have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
    have hsegLe : segOffset blk.instrs.val pos ≤ segOffset blk.instrs.val blk.instrs.val.length :=
      segOffset_mono hposLe
    have hdnLo : blockBase f b ≤ dn.val := by omega
    have hdnHi : dn.val < blockBase f (b + 1) := by
      rw [blockBase_succ hblt]; unfold blockSegCount
      have hblkEq : f.blocks.val[b]'hblt = blk := Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hb)
      rw [hblkEq]; omega
    rcases hsiteInfo hsite with ⟨b', blk', hb', hdn', hdp', hmem⟩ | ⟨b', i', blk', ins', hb', hi', _, hkind⟩
    · have hb'lt : b' < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb').1
      have hdn'Hi : dn.val < blockBase f (b' + 1) := by
        rw [blockBase_succ hb'lt, hdn']; unfold blockSegCount; omega
      have hbEq : b = b' := blockBase_disjoint hblt hb'lt hdnLo hdnHi (by omega) hdn'Hi
      subst hbEq
      cases Option.some.inj (hb.symm.trans hb')
      refine ⟨fun _ _ => hmem, fun _ _ => by omega, fun _ => by omega⟩
    · have hb'lt : b' < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb').1
      have hi'lt : i' < blk'.instrs.val.length := (List.getElem?_eq_some_iff.mp hi').1
      have hblk'Eq : f.blocks.val[b']'hb'lt = blk' :=
        Option.some.inj ((List.getElem?_eq_getElem hb'lt).symm.trans hb')
      rcases hkind with ⟨hedge, hdn', hdp'⟩ | ⟨t, hedge, hdn', hdp'⟩
      · have hsegLe' : segOffset blk'.instrs.val i' ≤ segOffset blk'.instrs.val blk'.instrs.val.length :=
          segOffset_mono (Nat.le_of_lt hi'lt)
        have hdn'Hi : dn.val < blockBase f (b' + 1) := by
          rw [blockBase_succ hb'lt, hblk'Eq, hdn']; unfold blockSegCount; omega
        have hbEq : b = b' := blockBase_disjoint hblt hb'lt hdnLo hdnHi (by omega) hdn'Hi
        subst hbEq; cases Option.some.inj (hb.symm.trans hb')
        have hsegEq : segOffset blk.instrs.val i' = segOffset blk.instrs.val pos := by omega
        refine ⟨fun h0 hlt => by omega, ?_, ?_⟩
        · intro hk hne
          by_contra hge
          by_cases heq : i' = pos
          · subst heq
            have hinsEq : ins' = blk.instrs.val[i']'hk :=
              Option.some.inj (hi'.symm.trans (List.getElem?_eq_getElem hk))
            exact hne (hinsEq ▸ hedge)
          · have hlt : pos < i' := by omega
            have hsucc := segOffset_succ hk
            have hec : segEdgeCount (blk.instrs.val[pos]'hk) = 1 := by
              unfold segEdgeCount; cases h : edgeOf (blk.instrs.val[pos]'hk) with
              | none => exact absurd h hne
              | some _ => rfl
            have hmono := segOffset_mono (instrs := blk.instrs.val) (k1 := pos + 1) (k2 := i') (by omega)
            omega
        · intro hlen; omega
      · have hsucc' := segOffset_succ hi'lt
        have hins'Eq : blk'.instrs.val[i']'hi'lt = ins' :=
          Option.some.inj ((List.getElem?_eq_getElem hi'lt).symm.trans hi')
        have hec' : segEdgeCount ins' = 1 := by unfold segEdgeCount; rw [hedge]; rfl
        have hsegLe' : segOffset blk'.instrs.val (i' + 1) ≤ segOffset blk'.instrs.val blk'.instrs.val.length :=
          segOffset_mono (Nat.succ_le_of_lt hi'lt)
        have hdn'Hi : dn.val < blockBase f (b' + 1) := by
          rw [blockBase_succ hb'lt, hblk'Eq, hdn']; unfold blockSegCount; rw [hins'Eq] at hsucc'; omega
        have hbEq : b = b' := blockBase_disjoint hblt hb'lt hdnLo hdnHi (by omega) hdn'Hi
        subst hbEq; cases Option.some.inj (hb.symm.trans hb')
        refine ⟨fun h0 _ => by rw [h0, segOffset_zero] at hdnEq; omega,
          fun _ _ => by omega, fun _ => by omega⟩
  refine {
    defined := P
    entry_def := fun eb heb v hdef => by
      obtain ⟨dn, dp, hsite, hin, hlt⟩ := hdef eb heb (by rw [blockBase_zero, segOffset_zero]; exact hclosed.entry_numbered)
      rw [blockBase_zero, segOffset_zero] at hin hlt
      have hdn0 : dn.val = 0 := hclosed.entry _ hin
      exact (hsiteInSeg heb (Nat.zero_le _) hsite (by rw [blockBase_zero, segOffset_zero]; exact hdn0)).1 rfl (hlt hdn0)
    step_instr := fun b pos blk ins v hb hins hdef => by
      by_cases hnum : SegmentNumbered d (blockBase f b + segOffset blk.instrs.val pos)
      · have hposLt : pos < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
        have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
        have hinsEq : blk.instrs.val[pos]'hposLt = ins :=
          Option.some.inj ((List.getElem?_eq_getElem hposLt).symm.trans hins)
        have hsucc := segOffset_succ hposLt
        rw [hinsEq] at hsucc
        cases hedge : edgeOf ins with
        | none =>
          have hec : segEdgeCount ins = 0 := by unfold segEdgeCount; rw [hedge]; rfl
          have hsegEq : segOffset blk.instrs.val (pos + 1) = segOffset blk.instrs.val pos := by omega
          obtain ⟨dn, dp, hsite, hin, hlt⟩ := hdef blk hb (by rw [hsegEq]; exact hnum)
          rw [hsegEq] at hin hlt
          by_cases hsame : dn.val = blockBase f b + segOffset blk.instrs.val pos
          · have hdpLt : dp.val < (pos + 1 : Nat) := hlt hsame
            by_cases hdpEq : dp.val = (pos : Int)
            · left
              rcases hsiteInfo hsite with ⟨_, _, _, _, hdp', _⟩ | ⟨b', i', blk', ins', hb'', hi'', hdest, hkind⟩
              · omega
              · rcases hkind with ⟨_, hdn', hdp'⟩ | ⟨_, _, _, hdp'⟩
                · have hb'lt : b' < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb'').1
                  have hi'lt : i' < blk'.instrs.val.length := (List.getElem?_eq_some_iff.mp hi'').1
                  have hblk'Eq : f.blocks.val[b']'hb'lt = blk' :=
                    Option.some.inj ((List.getElem?_eq_getElem hb'lt).symm.trans hb'')
                  have hblkEq : f.blocks.val[b]'hblt = blk :=
                    Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hb)
                  have hsegLe : segOffset blk.instrs.val pos ≤ segOffset blk.instrs.val blk.instrs.val.length :=
                    segOffset_mono (Nat.le_of_lt hposLt)
                  have hsegLe' : segOffset blk'.instrs.val i' ≤ segOffset blk'.instrs.val blk'.instrs.val.length :=
                    segOffset_mono (Nat.le_of_lt hi'lt)
                  have hbEq : b = b' := blockBase_disjoint (u := dn.val) hblt hb'lt (by omega)
                    (by rw [blockBase_succ hblt, hblkEq]; unfold blockSegCount; omega)
                    (by omega) (by rw [blockBase_succ hb'lt, hblk'Eq, hdn']; unfold blockSegCount; omega)
                  subst hbEq; cases Option.some.inj (hb.symm.trans hb'')
                  have hiEq : i' = pos := by omega
                  subst hiEq; cases Option.some.inj (hins.symm.trans hi'')
                  exact hdest
                · omega
            · right; intro blk' hb' _; cases Option.some.inj (hb.symm.trans hb')
              exact ⟨dn, dp, hsite, hin, fun _ => by omega⟩
          · right; intro blk' hb' _; cases Option.some.inj (hb.symm.trans hb')
            exact ⟨dn, dp, hsite, hin, fun h => absurd h hsame⟩
        | some t =>
          have hec : segEdgeCount ins = 1 := by unfold segEdgeCount; rw [hedge]; rfl
          have hsegEq : segOffset blk.instrs.val (pos + 1) = segOffset blk.instrs.val pos + 1 := by omega
          have hsegLt : segOffset blk.instrs.val pos < segOffset blk.instrs.val blk.instrs.val.length := by
            have := segOffset_mono (instrs := blk.instrs.val) (k1 := pos + 1) (k2 := blk.instrs.val.length) (by omega)
            omega
          have hblkEq : f.blocks.val[b]'hblt = blk := Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hb)
          have hIntra : SegmentEdge g (blockBase f b + segOffset blk.instrs.val pos)
              (blockBase f b + segOffset blk.instrs.val pos + 1) := by
            simpa [hblkEq] using hbs.intra_edge b hblt (segOffset blk.instrs.val pos) (by rwa [hblkEq])
          have hnum' : SegmentNumbered d (blockBase f b + segOffset blk.instrs.val (pos + 1)) := by
            rw [hsegEq, ← Nat.add_assoc]; exact hclosed.edge_numbered hIntra hnum
          obtain ⟨dn, dp, hsite, hin, hlt'⟩ := hdef blk hb hnum'
          by_cases hsame : dn.val = blockBase f b + segOffset blk.instrs.val pos + 1
          · left
            rcases hsiteInfo hsite with ⟨b', blk', hb'', hdn', _, _⟩ | ⟨b', i', blk', ins', hb'', hi'', hdest, hkind⟩
            · have hb'lt : b' < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb'').1
              have hbEq : b = b' := blockBase_disjoint (u := dn.val) hblt hb'lt (by omega)
                (by rw [blockBase_succ hblt, hblkEq]; unfold blockSegCount; omega)
                (by omega) (by rw [blockBase_succ hb'lt, hdn']; unfold blockSegCount; omega)
              subst hbEq; omega
            · have hb'lt : b' < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb'').1
              have hi'lt : i' < blk'.instrs.val.length := (List.getElem?_eq_some_iff.mp hi'').1
              have hblk'Eq : f.blocks.val[b']'hb'lt = blk' :=
                Option.some.inj ((List.getElem?_eq_getElem hb'lt).symm.trans hb'')
              rcases hkind with ⟨hedge', hdn', hdp'⟩ | ⟨t', hedge', hdn', _⟩
              · have hbEq : b = b' := blockBase_disjoint (u := dn.val) hblt hb'lt (by omega)
                  (by rw [blockBase_succ hblt, hblkEq]; unfold blockSegCount; omega)
                  (by omega)
                  (by
                    rw [blockBase_succ hb'lt, hblk'Eq, hdn']; unfold blockSegCount
                    have := segOffset_mono (instrs := blk'.instrs.val) (Nat.le_of_lt hi'lt); omega)
                subst hbEq; cases Option.some.inj (hb.symm.trans hb'')
                have hiGt : pos < i' := by
                  by_contra hle
                  have := segOffset_mono (instrs := blk.instrs.val) (k1 := i') (k2 := pos) (by omega)
                  omega
                have hltDp := hlt' (by omega)
                omega
              · have hsucc' := segOffset_succ hi'lt
                have hins'Eq : blk'.instrs.val[i']'hi'lt = ins' :=
                  Option.some.inj ((List.getElem?_eq_getElem hi'lt).symm.trans hi'')
                have hec' : segEdgeCount ins' = 1 := by unfold segEdgeCount; rw [hedge']; rfl
                have hbEq : b = b' := blockBase_disjoint (u := dn.val) hblt hb'lt (by omega)
                  (by rw [blockBase_succ hblt, hblkEq]; unfold blockSegCount; omega)
                  (by omega)
                  (by
                    rw [blockBase_succ hb'lt, hblk'Eq, hdn']; unfold blockSegCount
                    have := segOffset_mono (instrs := blk'.instrs.val) (k1 := i' + 1) (k2 := blk'.instrs.val.length) (Nat.succ_le_of_lt hi'lt)
                    rw [hins'Eq] at hsucc'; omega)
                subst hbEq; cases Option.some.inj (hb.symm.trans hb'')
                have hiEq : i' = pos := by
                  by_contra hne
                  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                  · have := segOffset_mono (instrs := blk.instrs.val) (k1 := i' + 1) (k2 := pos) (by omega)
                    rw [hins'Eq] at hsucc'; omega
                  · have := segOffset_mono (instrs := blk.instrs.val) (k1 := pos + 1) (k2 := i') (by omega)
                    omega
                subst hiEq; cases Option.some.inj (hins.symm.trans hi'')
                exact hdest
          · right; intro blk' hb' _; cases Option.some.inj (hb.symm.trans hb')
            have hinSrc : InDomInterval d dn.val (blockBase f b + segOffset blk.instrs.val pos) :=
              hclosed.predecessor hIntra hnum hsame (by rwa [hsegEq, ← Nat.add_assoc] at hin)
            refine ⟨dn, dp, hsite, hinSrc, fun hdnEq => ?_⟩
            exact (hsiteInSeg hb (Nat.le_of_lt hposLt) hsite hdnEq).2.1 hposLt (by rw [hinsEq, hedge]; simp)
      · right; intro blk' hb' hnum'; cases Option.some.inj (hb.symm.trans hb'); exact absurd hnum' hnum
    step_jump := fun b blk dst dstBlk args v hb hjump hdst hdef => by
      by_cases hnum : SegmentNumbered d (blockBase f b + segOffset blk.instrs.val blk.instrs.val.length)
      · have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
        have hdstLt : dst.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hdst).1
        have hblkEq : f.blocks.val[b]'hblt = blk := Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hb)
        have hEdge : SegmentEdge g (blockBase f b + segOffset blk.instrs.val blk.instrs.val.length) (blockBase f dst.val) := by
          simpa [hblkEq] using hbs.term_edge b hblt dst (by rw [hblkEq]; exact tcoTermJump_target hjump) hdstLt
        have hnumDst : SegmentNumbered d (blockBase f dst.val + segOffset dstBlk.instrs.val 0) := by
          rw [segOffset_zero, Nat.add_zero]; exact hclosed.edge_numbered hEdge hnum
        obtain ⟨dn, dp, hsite, hin, hlt⟩ := hdef dstBlk hdst hnumDst
        rw [segOffset_zero, Nat.add_zero] at hin hlt
        by_cases hsame : dn.val = blockBase f dst.val
        · exact .inl ((hsiteInSeg hdst (Nat.zero_le _) hsite (by rw [segOffset_zero, Nat.add_zero]; exact hsame)).1 rfl (hlt hsame))
        · right; intro blk' hb' _; cases Option.some.inj (hb.symm.trans hb')
          have hinSrc : InDomInterval d dn.val (blockBase f b + segOffset blk.instrs.val blk.instrs.val.length) :=
            hclosed.predecessor hEdge hnum hsame hin
          refine ⟨dn, dp, hsite, hinSrc, fun hdnEq => ?_⟩
          exact (hsiteInSeg hb (Nat.le_refl _) hsite hdnEq).2.2 rfl
      · right; intro blk' hb' hnum'; cases Option.some.inj (hb.symm.trans hb'); exact absurd hnum' hnum
    step_fail := fun b pos blk ins fb fbBlk v hb hins hfail hfb hdef => by
      intro blk' hb' hnum
      cases Option.some.inj (hb.symm.trans hb')
      have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
      have hposLt : pos < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
      have hfbLt : fb.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hfb).1
      have hblkEq : f.blocks.val[b]'hblt = blk := Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hb)
      have hinsEq : blk.instrs.val[pos]'hposLt = ins :=
        Option.some.inj ((List.getElem?_eq_getElem hposLt).symm.trans hins)
      have hedge : edgeOf ins = some fb := tcoInstrFail_edgeOf hfail
      have hfbParams : fbBlk.params.val = [] := by
        have hExc := (hstruct.2 b hblt).2 pos (by rw [hblkEq]; exact hposLt)
        have hExc' : ExcOK f ins := by simpa [hblkEq, hinsEq] using hExc
        obtain ⟨hfbLt', hnil⟩ := hExc' fb hedge
        have hfbEq : f.blocks.val[fb.val]'hfbLt' = fbBlk :=
          Option.some.inj ((List.getElem?_eq_getElem hfbLt').symm.trans hfb)
        exact hfbEq ▸ hnil
      have hEdge : SegmentEdge g (blockBase f b + segOffset blk.instrs.val pos) (blockBase f fb.val) := by
        have hinsAt : (f.blocks.val[b]'hblt).instrs.val[pos]'(by rw [hblkEq]; exact hposLt) = ins := by
          simp [hblkEq, hinsEq]
        simpa [hblkEq] using hbs.fail_edge b hblt pos (by rw [hblkEq]; exact hposLt) fb
          (by rw [hinsAt]; exact hedge) hfbLt
      have hnumFb : SegmentNumbered d (blockBase f fb.val + segOffset fbBlk.instrs.val 0) := by
        rw [segOffset_zero, Nat.add_zero]; exact hclosed.edge_numbered hEdge hnum
      obtain ⟨dn, dp, hsite, hin, hlt⟩ := hdef fbBlk hfb hnumFb
      rw [segOffset_zero, Nat.add_zero] at hin hlt
      by_cases hsame : dn.val = blockBase f fb.val
      · have hmem := (hsiteInSeg hfb (Nat.zero_le _) hsite (by rw [segOffset_zero, Nat.add_zero]; exact hsame)).1 rfl (hlt hsame)
        rw [hfbParams] at hmem; simp at hmem
      · have hinSrc : InDomInterval d dn.val (blockBase f b + segOffset blk.instrs.val pos) :=
          hclosed.predecessor hEdge hnum hsame hin
        refine ⟨dn, dp, hsite, hinSrc, fun hdnEq => ?_⟩
        exact (hsiteInSeg hb (Nat.le_of_lt hposLt) hsite hdnEq).2.1 hposLt (by rw [hinsEq, hedge]; simp)
    instr_uses_def := fun b pos blk ins u hb hins hu => by
      intro blk' hb' hnum
      cases Option.some.inj (hb.symm.trans hb')
      have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
      have hposLt : pos < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
      have hposLt32 : pos < 2 ^ 32 := by have := hblkInstrLt32 hb; omega
      let bU : Usize := UScalar.ofNat b (ofNat_usize_bound b
        (by have := verify_code_blocks_bound hverify; omega))
      let iU : Usize := UScalar.ofNat pos (ofNat_usize_bound pos hposLt32)
      have hbUVal : bU.val = b := by simp [bU]
      have hiUVal : iU.val = pos := by simp [iU]
      have hblkEq : f.blocks.val[bU.val]'(by omega) = blk := by
        simpa [hbUVal] using Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hb)
      have hinsEq : (f.blocks.val[bU.val]'(by omega)).instrs.val[iU.val]'(by rw [hblkEq]; omega) = ins := by
        have : blk.instrs.val[pos]'hposLt = ins := Option.some.inj ((List.getElem?_eq_getElem hposLt).symm.trans hins)
        simpa [hblkEq, hiUVal] using this
      obtain ⟨uses, base, seg, node, husesOk, hbaseOk, hsegOk, haddOk, hchk⟩ :=
        (hall bU (by omega)).2 iU (by rw [hblkEq]; omega)
      rw [hinsEq] at husesOk
      have huMem : u ∈ uses.val := tcoInstrOperands_subset_uses husesOk u hu
      have hnodeVal : node.val = blockBase f b + segOffset blk.instrs.val pos := by
        obtain ⟨_, hbaseEq⟩ := vidx_ok _ _ _ hbaseOk
        have hbv := hbs.base_val bU.val (by omega)
        have hsegV := hbs.seg_of_val bU iU (by omega) (by rw [hblkEq]; omega) seg hsegOk
        have hadd := u32_add_val _ _ _ haddOk
        rw [hadd, hbaseEq, hbv, hsegV, hblkEq, hbUVal, hiUVal]
      have hres := hcheckedToP hposLt32 (hnodeVal.symm ▸ hnum) (hchk u huMem)
      simpa [hnodeVal] using hres
    term_uses_def := fun b blk u hb hu => by
      intro blk' hb' hnum
      cases Option.some.inj (hb.symm.trans hb')
      have hblt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
      have hlenLt32 : blk.instrs.val.length < 2 ^ 32 := hblkInstrLt32 hb
      let bU : Usize := UScalar.ofNat b (ofNat_usize_bound b
        (by have := verify_code_blocks_bound hverify; omega))
      have hbUVal : bU.val = b := by simp [bU]
      have hblkEq : f.blocks.val[bU.val]'(by omega) = blk := by
        simpa [hbUVal] using Option.some.inj ((List.getElem?_eq_getElem hblt).symm.trans hb)
      obtain ⟨uses, node, husesOk, htnodeOk, hchk⟩ := (hall bU (by omega)).1
      rw [hblkEq] at husesOk htnodeOk
      have huMem : u ∈ uses.val := tcoTermOperands_subset_uses husesOk u hu
      have hnodeVal : node.val = blockBase f b + segOffset blk.instrs.val blk.instrs.val.length := by
        have htv := hbs.term_node_val bU (by omega) node (by rwa [hblkEq])
        rw [htv, hblkEq, hbUVal]
      have hlenEq : alloc.vec.Vec.len blk.instrs = UScalar.ofNat blk.instrs.val.length
          (ofNat_usize_bound blk.instrs.val.length hlenLt32) := by
        apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len]
      rw [hblkEq, hlenEq] at hchk
      have hres := hcheckedToP hlenLt32 (hnodeVal.symm ▸ hnum) (hchk u huMem)
      simpa [hnodeVal] using hres
  }

end BeamcProofs.Opt.Extracted.TcoConcrete
