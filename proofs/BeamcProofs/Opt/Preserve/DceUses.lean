import BeamcProofs.Opt.Preserve.DceStruct
import BeamcProofs.Opt.Preserve.UseTransfer
import BeamcProofs.Opt.Preserve.FilterIndex
import BeamcProofs.Opt.Preserve.SegOf
import BeamcProofs.Opt.FullPassSound.Dce.Liveness
import BeamcProofs.Opt.FullPassSound.Dce.OperandFacts
import BeamcProofs.Opt.FullPassSound.Dce.OmittedExecution
/-
  DCE keeps every instruction use preceded by its definition.

  A kept instruction reads only live values; a live value's definition (a kept parameter or a
  kept instruction) survives at the image of its source position, in the same segment.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Dce
open BeamcProofs.Opt.Extracted.InstDce (Required requiredInstructions)

theorem i64_cast_val (i : Std.Usize) (hi : i.val < 2 ^ 32) :
    (UScalar.hcast .I64 i : Std.I64).val = (i.val : Int) := by
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.numBits, Int.bmod]; omega

/-- The keep predicate DCE filters each block with. -/
noncomputable def keepP (types : Slice ssa.ValType) (live : opt.util.BitSet) : ssa.SsaInstr → Bool := by
  classical
  exact fun ins => decide (Required types live ins)

theorem required_eq_filter (types : Slice ssa.ValType) (live : opt.util.BitSet)
    (l : List ssa.SsaInstr) : requiredInstructions types live l = l.filter (keepP types live) := by
  unfold requiredInstructions keepP; rfl

theorem keepP_edge_none {types : Slice ssa.ValType} {live : opt.util.BitSet} {x : ssa.SsaInstr}
    (h : keepP types live x = false) : edgeOf x = none := by
  cases e : edgeOf x with
  | none => rfl
  | some t =>
    have := edge_required types live (ins := x) (by simp [e])
    simp [keepP, this] at h

/-- A live value defined by an instruction makes that instruction required. -/
theorem defines_live_required {types : Slice ssa.ValType} {live : opt.util.BitSet}
    {ins : ssa.SsaInstr} {v : ssa.ValId}
    (mem : v ∈ FullPassSound.Gvn.verifierDestinations ins) (hv : bmem live v.val = true) :
    Required types live ins := by
  obtain ⟨values, run⟩ := production_definitions_exist ins
  exact .inr ⟨values, v, run, by rw [production_destinations run]; exact mem, hv⟩

/-- The segment of a kept instruction is unchanged. -/
theorem dce_seg_of {f g : ssa.SsaFunction} (sel : Selection f g)
    {G G' : ssa.verify.SegGraph} (runF : ssa.verify.build_segments f = ok G)
    (runG : ssa.verify.build_segments g = ok G')
    (rowsF : RowsFit f.blocks.val) (rowsG : RowsFit g.blocks.val)
    {bU jU jU' : Std.Usize} (hbf : bU.val < f.blocks.val.length) (hbg : bU.val < g.blocks.val.length)
    (hj' : jU'.val < g.blocks.val[bU.val].instrs.val.length)
    (hj : jU.val = keptIndex (keepP f.val_types.deref sel.live) f.blocks.val[bU.val].instrs.val jU'.val)
    {segment : Std.U32} (hs : ssa.verify.SegGraph.seg_of G bU jU = ok segment) :
    ssa.verify.SegGraph.seg_of G' bU jU' = ok segment := by
  have hg := dce_instrs sel bU.val hbf hbg
  rw [required_eq_filter] at hg
  have hj'f : jU'.val < (f.blocks.val[bU.val].instrs.val.filter
      (keepP f.val_types.deref sel.live)).length := by rw [← hg]; exact hj'
  have hjf : jU.val < f.blocks.val[bU.val].instrs.val.length := by
    rw [hj]; exact keptIndex_lt _ _ _ hj'f
  obtain ⟨s, hsF, hsv⟩ := seg_of_ok runF rowsF bU jU hbf hjf
  obtain ⟨s', hsG, hsv'⟩ := seg_of_ok runG rowsG bU jU' hbg hj'
  rw [hs] at hsF
  cases Result.ok_injective hsF
  rw [hsG]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hsv, hsv', hj]
  have := segOffset_filter (keepP f.val_types.deref sel.live) f.blocks.val[bU.val].instrs.val
    (fun x _ h => keepP_edge_none h) jU'.val hj'f
  rw [← this]
  simp only [hg]

/-- Where a live value's definition lands after DCE: the same parameter, or the kept
instruction at the image index, with the same node and a position at the image index. -/
theorem dce_def_image {f g : ssa.SsaFunction} (sel : Selection f g)
    (fit : f.blocks.val.length ≤ 2 ^ 32)
    (supported : ∀ block ∈ f.blocks.val, noSwitch block.term)
    {G G' : ssa.verify.SegGraph} (runF : ssa.verify.build_segments f = ok G)
    (runG : ssa.verify.build_segments g = ok G')
    (rowsF : RowsFit f.blocks.val) (rowsG : RowsFit g.blocks.val) (baseEq : G'.base = G.base)
    {v : ssa.ValId} (live : bmem sel.live v.val = true) {l : DefLoc} {n : Std.U32} {p : Std.I64}
    (hdef : DefinedAt f v.val l) (hsite : SiteAt f G l n p) :
    ∃ l' p', DefinedAt g v.val l' ∧ SiteAt g G' l' n p' ∧ l'.block = l.block ∧
      ((p' = p ∧ p.val = -1) ∨ ∃ j j', ∃ hb : l.block < f.blocks.val.length, l = .instr l.block j ∧
        l' = .instr l.block j' ∧ p.val = j ∧ p'.val = j' ∧
        j = keptIndex (keepP f.val_types.deref sel.live) f.blocks.val[l.block].instrs.val j') := by
  obtain ⟨hlen, _⟩ := dce_skeleton sel fit supported
  cases l with
  | param b2 =>
    obtain ⟨hb2, x, hx, ex⟩ := hdef
    have := valId_ext ex; subst this
    have hb2g : b2 < g.blocks.val.length := hlen ▸ hb2
    obtain ⟨bU, hbU, hbase, hp⟩ := hsite
    refine ⟨.param b2, p, ⟨hb2g, x, ?_, rfl⟩, ⟨bU, hbU, by rw [baseEq]; exact hbase, hp⟩, rfl,
      .inl ⟨rfl, by rw [hp]; rfl⟩⟩
    rw [dce_params sel b2 hb2 hb2g]
    split
    · exact hx
    · exact List.mem_filter.mpr ⟨hx, live⟩
  | instr b2 j =>
    obtain ⟨hb2, hj, x, hx, ex⟩ := hdef
    have := valId_ext ex; subst this
    have hb2g : b2 < g.blocks.val.length := hlen ▸ hb2
    have req : keepP f.val_types.deref sel.live f.blocks.val[b2].instrs.val[j] = true := by
      simp only [keepP, decide_eq_true_eq]
      exact defines_live_required hx live
    obtain ⟨j', hj'f, hkj⟩ := keptIndex_surj _ _ j hj req
    have hg := dce_instrs sel b2 hb2 hb2g
    rw [required_eq_filter] at hg
    have hj'g : j' < g.blocks.val[b2].instrs.val.length := by rw [hg]; exact hj'f
    have same : g.blocks.val[b2].instrs.val[j'] = f.blocks.val[b2].instrs.val[j] := by
      obtain ⟨hk, _, he⟩ := keptIndex_spec _ f.blocks.val[b2].instrs.val j' hj'f
      rw [List.getElem_of_eq hg hj'g, he]
      simp only [hkj]
    obtain ⟨bU, iU, _, _, base, segment, hbU, hiU, hbase, hseg, hpos⟩ := hsite
    have hj'lt : j' < 2 ^ 32 := by
      have := g.blocks.val[b2].instrs.property; unfold RowsFit at rowsG
      have h1 := List.getElem_mem hb2g
      have h2 : g.blocks.val[b2].instrs.val.length + 1 ≤
          (g.blocks.val.map fun blk => blk.instrs.val.length + 1).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨_, h1, rfl⟩)
      omega
    let jU' : Std.Usize := UScalar.ofNatCore j' (by scalar_tac)
    have hjU' : jU'.val = j' := UScalar.ofNatCore_val_eq ..
    have hseg' : ssa.verify.SegGraph.seg_of G' bU jU' = ok segment := by
      subst hbU
      exact dce_seg_of sel runF runG rowsF rowsG hb2 hb2g (by rw [hjU']; exact hj'g)
        (by rw [hjU', hiU, hkj]) hseg
    rcases hpos with ⟨e, hn, hp⟩ | ⟨t, c, e, hc, hn, hp⟩
    · refine ⟨.instr b2 j', UScalar.hcast .I64 jU', ⟨hb2g, hj'g, x, by rw [same]; exact hx, rfl⟩,
        ⟨bU, jU', hb2g, hj'g, base, segment, hbU, hjU', by rw [baseEq]; exact hbase, hseg',
          .inl ⟨by rw [same]; exact e, hn, rfl⟩⟩, rfl, .inr ⟨j, j', hb2, rfl, rfl, ?_, ?_, hkj.symm⟩⟩
      · have hjlt : j < 2 ^ 32 := by
          unfold RowsFit at rowsF
          have h2 : f.blocks.val[b2].instrs.val.length + 1 ≤
              (f.blocks.val.map fun blk => blk.instrs.val.length + 1).sum :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem hb2, rfl⟩)
          omega
        rw [hp, i64_cast_val iU (by rw [hiU]; exact hjlt), hiU]
      · rw [i64_cast_val jU' (by rw [hjU']; exact hj'lt), hjU']
    · refine ⟨.instr b2 j', p, ⟨hb2g, hj'g, x, by rw [same]; exact hx, rfl⟩,
        ⟨bU, jU', hb2g, hj'g, base, segment, hbU, hjU', by rw [baseEq]; exact hbase, hseg',
          .inr ⟨t, c, by rw [same]; exact e, hc, hn, hp⟩⟩, rfl, .inl ⟨rfl, by rw [hp]; rfl⟩⟩

theorem node_same_block {f : ssa.SsaFunction}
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
    have hsucc := blockBase_succ hblt
    rw [hblkEq, blockSegCount] at hsucc
    have hmono := segOffset_mono (instrs := blk.instrs.val) hk
    omega
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hltBlock hb1 hk1
    have h2 : blockBase f (b1 + 1) ≤ blockBase f b2 :=
      blockBase_mono (Nat.succ_le_of_lt hlt)
    omega
  · have h1 := hltBlock hb2 hk2
    have h2 : blockBase f (b2 + 1) ≤ blockBase f b1 :=
      blockBase_mono (Nat.succ_le_of_lt hgt)
    omega

theorem add_u32_val {a b c : Std.U32} (h : a + b = ok c) : c.val = a.val + b.val := by
  have := UScalar.add_equiv a b
  rw [h] at this
  simp at this
  omega

theorem rows_instr_lt {f : ssa.SsaFunction} (rows : RowsFit f.blocks.val) {b : Nat}
    (hb : b < f.blocks.val.length) : f.blocks.val[b].instrs.val.length < 2 ^ 32 := by
  unfold RowsFit at rows
  have h2 : f.blocks.val[b].instrs.val.length + 1 ≤
      (f.blocks.val.map fun blk => blk.instrs.val.length + 1).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem hb, rfl⟩)
  omega

/-- Every kept instruction's uses stay preceded by their definitions after DCE. -/
theorem dce_instr_uses {f g : ssa.SsaFunction} (sel : Selection f g)
    (locations : ProductionDefinitions f sel.defs)
    (fit : f.blocks.val.length ≤ 2 ^ 32)
    (supported : ∀ block ∈ f.blocks.val, noSwitch block.term)
    {G G' : ssa.verify.SegGraph} (runF : ssa.verify.build_segments f = ok G)
    (runG : ssa.verify.build_segments g = ok G')
    (rowsF : RowsFit f.blocks.val) (rowsG : RowsFit g.blocks.val) (baseEq : G'.base = G.base)
    (walks : ∀ n path, SegmentWalk G' n path → SegmentWalk G n path)
    {defs : ssa.verify.Defs} (hall : UsesPrecede f G defs)
    {defs' : ssa.verify.Defs}
    (sound' : DefTableSound defs' (SsaDefSite g G'))
    (nodup' : (g.blocks.val.flatMap FullPassSound.Gvn.verifierBlockDefinitions).Nodup)
    (complete' : ∀ x ∈ g.blocks.val.flatMap FullPassSound.Gvn.verifierBlockDefinitions,
      ∃ node, defs'.node.val[x.val]? = some node ∧ node ≠ ssa.verify.NONE)
    (bU iU' : Std.Usize) (hbg : bU.val < g.blocks.val.length)
    (hi' : iU'.val < g.blocks.val[bU.val].instrs.val.length) :
    InstrPrecedes g G' defs' bU iU' g.blocks.val[bU.val].instrs.val[iU'.val] := by
  obtain ⟨hlen, _⟩ := dce_skeleton sel fit supported
  have hbf : bU.val < f.blocks.val.length := hlen ▸ hbg
  set P := keepP f.val_types.deref sel.live
  set l := f.blocks.val[bU.val].instrs.val
  have hg := dce_instrs sel bU.val hbf hbg
  rw [required_eq_filter] at hg
  have hi'f : iU'.val < (l.filter P).length := by rw [← hg]; exact hi'
  obtain ⟨hk, hkp, hke⟩ := keptIndex_spec P l iU'.val hi'f
  have same : g.blocks.val[bU.val].instrs.val[iU'.val] = l[keptIndex P l iU'.val] := by
    rw [List.getElem_of_eq hg hi', hke]
  have hilt := rows_instr_lt rowsF hbf
  have hpow : (2 : Nat) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
    apply Nat.pow_le_pow_right (by decide); cases System.Platform.numBits_eq <;> simp [*]
  let jU : Std.Usize := UScalar.ofNatCore (keptIndex P l iU'.val)
    (lt_of_lt_of_le (hk.trans hilt) hpow)
  have hjU : jU.val = keptIndex P l iU'.val := UScalar.ofNatCore_val_eq ..
  have hjf : jU.val < f.blocks.val[bU.val].instrs.val.length := by rw [hjU]; exact hk
  obtain ⟨uses, base, seg, node, huses, hbase, hseg, hnode, hcheck⟩ := (hall bU hbf).2 jU hjf
  have hins : f.blocks.val[bU.val].instrs.val[jU.val] = l[keptIndex P l iU'.val] := by
    simp only [hjU]; rfl
  rw [hins] at huses
  refine ⟨uses, base, seg, node, by rw [same]; exact huses, by rw [baseEq]; exact hbase,
    dce_seg_of sel runF runG rowsF rowsG hbf hbg hi' hjU hseg, hnode, fun v hv => ?_⟩
  -- the use is live
  have hb32 : bU.val < 2 ^ 32 := lt_of_lt_of_le hbf fit
  have hj32 : jU.val < 2 ^ 32 := by rw [hjU]; exact hk.trans hilt
  let bR : Std.U32 := UScalar.ofNatCore bU.val (by simpa using hb32)
  let jR : Std.U32 := UScalar.ofNatCore jU.val (by simpa using hj32)
  have hbR : bR.val = bU.val := UScalar.ofNatCore_val_eq ..
  have hjR : jR.val = jU.val := UScalar.ofNatCore_val_eq ..
  have atBlock : f.blocks.val[bR.val]? = some f.blocks.val[bU.val] := by
    rw [hbR]; exact List.getElem?_eq_getElem hbf
  have atInstr : f.blocks.val[bU.val].instrs.val[jR.val]? = some l[keptIndex P l iU'.val] := by
    rw [hjR, hjU]; exact List.getElem?_eq_getElem hk
  have kept : Required f.val_types.deref sel.live l[keptIndex P l iU'.val] := by
    simpa [P, keepP] using hkp
  have live : bmem sel.live v.val = true :=
    Extracted.InstDceLive.kept_instruction_reads_live sel.exactLive atBlock atInstr
      (fun _ _ => locations.instr atBlock atInstr) kept
      ⟨uses, production_instruction_uses huses, v, hv, rfl⟩
  have spec := build_segments_sound (so_instr_sum_lt rowsF) runF
  refine precedes_transfer sound' nodup' complete' walks (hcheck v hv) (fun lc n p hdef hsite => ?_)
  obtain ⟨l', p', hd', hs', hblk, hrel⟩ :=
    dce_def_image sel fit supported runF runG rowsF rowsG baseEq live hdef hsite
  refine ⟨l', p', hd', hs', fun hn hlt => ?_⟩
  have hi'32 : iU'.val < 2 ^ 32 := by
    have := rows_instr_lt rowsG hbg; omega
  rw [i64_cast_val iU' hi'32]
  rcases hrel with ⟨rfl, hp1⟩ | ⟨jd, jd', hb2, hl, hl', hpv, hp'v, hkey⟩
  · rw [hp1]; omega
  · rw [hp'v]
    rw [i64_cast_val jU hj32, hpv, hjU] at hlt
    have hjd : jd < keptIndex P l iU'.val := by exact_mod_cast hlt
    -- the definition and the use are in the same block
    have hsame : lc.block = bU.val := by
      obtain ⟨b2U, d2U, _, hjd2, base2, seg2, hb2U, hd2U, hbase2, hseg2, hpos2⟩ := by
        rw [hl] at hsite; exact hsite
      rcases hpos2 with ⟨_, hn2, _⟩ | ⟨_, _, _, _, _, hp2⟩
      · have v1 := add_u32_val hn2
        have v2 := add_u32_val hnode
        have bv2 := spec.base_val b2U.val (by rw [hb2U]; exact hb2)
        have bv1 := spec.base_val bU.val hbf
        have sv2 := spec.seg_of_val b2U d2U (by rw [hb2U]; exact hb2) (by simp only [hb2U, hd2U]; exact hjd2) _ hseg2
        have sv1 := spec.seg_of_val bU jU hbf hjf _ hseg
        obtain ⟨_, e2⟩ := index_usize_getElem hbase2
        obtain ⟨_, e1⟩ := index_usize_getElem hbase
        subst e1 e2
        rw [hn] at v1
        have heq : blockBase f b2U.val + segOffset (f.blocks.val[b2U.val]'(by rw [hb2U]; exact hb2)).instrs.val d2U.val =
            blockBase f bU.val + segOffset f.blocks.val[bU.val].instrs.val jU.val := by
          rw [← bv2, ← bv1, ← sv2, ← sv1]; omega
        have := node_same_block (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem hbf)
          (Nat.le_of_lt (by simp only [hb2U, hd2U]; exact hjd2)) (Nat.le_of_lt hjf) heq
        rw [← hb2U]; exact this
      · exfalso; rw [hp2] at hpv; simp at hpv
    rw [hl'] at hd'
    obtain ⟨_, hjd'g, _⟩ := hd'
    simp only [hsame] at hjd'g hkey
    change jd = keptIndex P l jd' at hkey
    have hjd'f : jd' < (l.filter P).length := by rw [← hg]; exact hjd'g
    by_contra hge
    have hle : iU'.val ≤ jd' := by omega
    rcases Nat.lt_or_eq_of_le hle with hlt2 | heq2
    · have := keptIndex_strictMono P l iU'.val jd' hlt2 hjd'f
      omega
    · subst heq2; omega

end BeamcProofs.Opt.Preserve
