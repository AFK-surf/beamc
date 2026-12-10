import BeamcProofs.Opt.Preserve.EmitWalks
import BeamcProofs.Opt.Preserve.MergeUses
/-
  Emitting instructions keeps every use preceded by its definition.

  An output use sits in the output segment of its source position. Its value is either an input
  value (still defined: its source instruction keeps a replacement) whose input definition
  precedes the source position, or a fresh value whose source position dominates the use's
  (`EmitUseOK`). An output walk to the use lifts to an input walk (`walk_lift'`), which meets
  the definition's source segment, so the output walk meets its image. When the two images are
  one output segment, the definition's source position comes first; the reverse order would
  make two distinct reachable input segments dominate each other. The block is reachable
  because one of its edges is dropped (`reachDrop`).
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)

/-- `v` is a destination of a source instruction without a replacement. -/
def DroppedDef (f : ssa.SsaFunction) (ex : Nat → Nat → Expansion) (v : ssa.ValId) : Prop :=
  ∃ b, ∃ hb : b < f.blocks.val.length, ∃ i, ∃ hi : i < f.blocks.val[b].instrs.val.length,
    (ex b i).repl = none ∧ v ∈ verifierDestinations f.blocks.val[b].instrs.val[i]

/-- `v` is a destination of fresh instruction `r` of the expansion of source `(b, j)`. -/
def FreshDef (f : ssa.SsaFunction) (ex : Nat → Nat → Expansion) (v : ssa.ValId) (b j r : Nat) : Prop :=
  ∃ hb : b < f.blocks.val.length, ∃ hj : j < f.blocks.val[b].instrs.val.length,
    ∃ hr : r < (ex b j).fresh.length, v ∈ verifierDestinations ((ex b j).fresh[r])

/-- The input segment of source position `i` of block `b` (`0` off the function). -/
def srcNode (f : ssa.SsaFunction) (b i : Nat) : Nat :=
  blockBase f b + segOffset (f.blocks.val[b]?.map (·.instrs.val) |>.getD []) i

theorem srcNode_eq {f : ssa.SsaFunction} {b : Nat} (hb : b < f.blocks.val.length) (i : Nat) :
    srcNode f b i = blockBase f b + segOffset f.blocks.val[b].instrs.val i := by
  simp [srcNode, List.getElem?_eq_getElem hb]

/-- What an output use of `v`, in output `r` of the expansion of source `(b, i)`, needs: an input
value still defined in the output whose input definition precedes source position `i`, or a
fresh value defined earlier in the same expansion or at a source position dominating `(b, i)`
(and earlier when the two share an input segment). -/
def EmitUseOK (f : ssa.SsaFunction) (ex : Nat → Nat → Expansion) (G : ssa.verify.SegGraph)
    (defs : ssa.verify.Defs) (b i r : Nat) (v : ssa.ValId) : Prop :=
  ((∃ (node : Std.U32) (pos : Std.I64), node.val = srcNode f b i ∧ pos.val = i ∧
      Precedes f G defs v node pos) ∧ ¬ DroppedDef f ex v) ∨
  ∃ b' j r', FreshDef f ex v b' j r' ∧
    ((b' = b ∧ j = i ∧ r' < r) ∨
      ((∀ path, SegmentWalk G (srcNode f b i) path → srcNode f b' j ∈ path) ∧
        (srcNode f b' j = srcNode f b i → j < i)))

namespace Emission

variable {f g : ssa.SsaFunction} {ex : Nat → Nat → Expansion} (d : Emission f g ex)
include d

theorem out_length_repl {b : Nat} {i : Nat} {r : ssa.SsaInstr} (hrep : (ex b i).repl = some r) :
    ((ex b i).out).length = (ex b i).fresh.length + 1 := by
  simp [Expansion.out, hrep]

theorem out_repl_at {b : Nat} {i : Nat} {r : ssa.SsaInstr} (hrep : (ex b i).repl = some r) :
    ∃ h : (ex b i).fresh.length < ((ex b i).out).length, ((ex b i).out)[(ex b i).fresh.length] = r := by
  refine ⟨by rw [d.out_length_repl hrep]; omega, ?_⟩
  simp [Expansion.out, hrep]

theorem out_fresh_at {b : Nat} {i r : Nat} (hr : r < (ex b i).fresh.length) :
    ∃ h : r < ((ex b i).out).length, ((ex b i).out)[r] = (ex b i).fresh[r] := by
  have h : r < ((ex b i).out).length := by simp [Expansion.out]; omega
  refine ⟨h, ?_⟩
  have e : ((ex b i).out)[r]? = (ex b i).fresh[r]? := by
    simp only [Expansion.out]; exact List.getElem?_append_left hr
  rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem hr] at e
  exact Option.some.inj e

theorem edgeTotal_repl {b : Nat} {i : Nat} {r : ssa.SsaInstr} (hb : b < f.blocks.val.length)
    (hi : i < f.blocks.val[b].instrs.val.length) (hrep : (ex b i).repl = some r) :
    edgeTotal (ex b i).out = segEdgeCount r := by
  obtain ⟨h, he⟩ := d.out_repl_at hrep
  have hlen := d.out_length_repl hrep
  have e1 := d.fresh_seg hb hi h
  unfold edgeTotal
  rw [hlen, segOffset_succ (by omega), e1, Nat.zero_add]
  simp only [he]

/-- The output instruction at a position inside an expansion. -/
theorem g_at {b : Nat} (hb : b < f.blocks.val.length) {i : Nat}
    (hi : i < f.blocks.val[b].instrs.val.length) {r : Nat} (hr : r < ((ex b i).out).length) :
    ∃ hk : (emitList (fun j => (ex b j).out) i).length + r < (g.blocks.val[b]'(d.lenG hb)).instrs.val.length,
      (g.blocks.val[b]'(d.lenG hb)).instrs.val[(emitList (fun j => (ex b j).out) i).length + r] =
        ((ex b i).out)[r] := by
  obtain ⟨hk, he⟩ := emitList_at (fun j => (ex b j).out) hi hr
  have hgl := d.instrs' hb
  exact ⟨by rw [hgl]; exact hk, by rw [← he]; exact List.getElem_of_eq hgl _⟩

theorem emitLen_lt {b : Nat} {j i : Nat} (hji : j < i) {r : Nat} (hr : r < ((ex b j).out).length) :
    (emitList (fun j => (ex b j).out) j).length + r < (emitList (fun j => (ex b j).out) i).length := by
  have := emitList_length_succ (fun j => (ex b j).out) j
  have := emitList_length_mono (fun j => (ex b j).out) (show j + 1 ≤ i by omega)
  omega

/-- Where a still-defined input definition lands in the output. -/
theorem def_map {G G' : ssa.verify.SegGraph} (specF : BuildSegmentsSpec f G)
    (specG : BuildSegmentsSpec g G') (rowsF : RowsFit f.blocks.val) (rowsG : RowsFit g.blocks.val)
    {v : ssa.ValId} (kept : ¬ DroppedDef f ex v) {lf : DefLoc} (hdf : DefinedAt f v.val lf) :
    ∃ lg, DefinedAt g v.val lg ∧ ∀ {nf pf ng pg}, SiteAt f G lf nf pf → SiteAt g G' lg ng pg →
      EmPre f g ex ng.val nf.val ∧
      (pg.val = -1 ∨ ∃ b j, ∃ hb : b < f.blocks.val.length,
        ∃ hj : j < f.blocks.val[b].instrs.val.length,
        (ex b j).fresh.length < ((ex b j).out).length ∧
        pg.val = (emitList (fun j => (ex b j).out) j).length + (ex b j).fresh.length ∧
        nf.val = blockBase f b + segOffset f.blocks.val[b].instrs.val (j + 1) ∧
        (pf.val = j ∨ (pf.val = -1 ∧ segEdgeCount f.blocks.val[b].instrs.val[j] = 1))) := by
  cases lf with
  | param b =>
    obtain ⟨hb, x, hx, ex'⟩ := hdf
    have hbg := d.lenG hb
    refine ⟨.param b, ⟨hbg, x, by rw [d.params b hb hbg]; exact hx, ex'⟩, fun hsf hsg => ?_⟩
    obtain ⟨nfv, _⟩ := site_param_vals specF hsf hb
    obtain ⟨ngv, pgv⟩ := site_param_vals specG hsg hbg
    refine ⟨⟨b, hb, 0, Nat.zero_le _, by rw [nfv, segOffset_zero, Nat.add_zero], ?_⟩, .inl pgv⟩
    rw [ngv, eOff_zero, Nat.add_zero]
  | instr b j =>
    obtain ⟨hb, hj, x, hx, ex'⟩ := hdf
    obtain ⟨r, hrep⟩ : ∃ r, (ex b j).repl = some r := by
      cases e : (ex b j).repl with
      | none => exact absurd ⟨b, hb, j, hj, e, valId_ext ex' ▸ hx⟩ kept
      | some r => exact ⟨r, rfl⟩
    obtain ⟨hr, hrat⟩ := d.out_repl_at hrep
    obtain ⟨hk, hat⟩ := d.g_at hb hj hr
    rw [hrat] at hat
    have hdst := d.replDst b hb j hj r hrep
    refine ⟨.instr b ((emitList (fun j => (ex b j).out) j).length + (ex b j).fresh.length),
      ⟨d.lenG hb, hk, x, by rw [hat, hdst]; exact hx, ex'⟩, fun hsf hsg => ?_⟩
    obtain ⟨_, _, nfv, pfv⟩ := site_instr_vals specF rowsF hsf
    obtain ⟨_, _, ngv, pgv⟩ := site_instr_vals specG rowsG hsg
    simp only [hat] at ngv pgv
    have hsucc := segOffset_succ hj
    have hgs := d.seg_inside hb hj hr.le
    rw [d.fresh_seg hb hj hr, Nat.add_zero] at hgs
    have e1 := eOff_succ ex b j
    rw [d.edgeTotal_repl hb hj hrep] at e1
    have hsame : segEdgeCount r = segEdgeCount f.blocks.val[b].instrs.val[j] ∨
        segEdgeCount r = 0 := by
      rcases d.replEdge b hb j hj r hrep with e | e
      · left; simp [segEdgeCount, e]
      · right; simp [segEdgeCount, e]
    refine ⟨⟨b, hb, j + 1, hj, by rw [nfv, hsucc]; omega, by rw [ngv, hgs, e1]; omega⟩, ?_⟩
    cases hre : edgeOf r with
    | some t => left; rw [pgv]; simp [hre]
    | none =>
      right
      refine ⟨b, j, hb, hj, hr, by rw [pgv]; simp [hre], by rw [nfv, hsucc]; omega, ?_⟩
      cases hfe : edgeOf f.blocks.val[b].instrs.val[j] with
      | none => left; rw [pfv]; simp [hfe]
      | some t => right; exact ⟨by rw [pfv]; simp [hfe], by simp [segEdgeCount, hfe]⟩

/-- The output site of a fresh definition. -/
theorem fresh_map {G' : ssa.verify.SegGraph} (specG : BuildSegmentsSpec g G') (rowsG : RowsFit g.blocks.val)
    {v : ssa.ValId} {b j r : Nat} (hfd : FreshDef f ex v b j r) :
    ∃ lg, DefinedAt g v.val lg ∧ ∀ {ng pg}, SiteAt g G' lg ng pg →
      ng.val = blockBase g b + eOff ex b j ∧
      pg.val = (emitList (fun j => (ex b j).out) j).length + r := by
  obtain ⟨hb, hj, hr, hv⟩ := hfd
  obtain ⟨hr', hfat⟩ := d.out_fresh_at hr
  obtain ⟨hk, hat⟩ := d.g_at hb hj hr'
  rw [hfat] at hat
  refine ⟨.instr b ((emitList (fun j => (ex b j).out) j).length + r),
    ⟨d.lenG hb, hk, v, by rw [hat]; exact hv, rfl⟩, fun hsg => ?_⟩
  obtain ⟨_, _, ngv, pgv⟩ := site_instr_vals specG rowsG hsg
  simp only [hat] at ngv pgv
  have hne := d.freshEdge b hb j hj _ (List.getElem_mem hr)
  have hgs := d.seg_inside hb hj hr'.le
  rw [d.fresh_seg hb hj hr', Nat.add_zero] at hgs
  refine ⟨by rw [ngv, hgs]; simp [segEdgeCount, hne], by rw [pgv]; simp [hne]⟩

/-- Two input segments of one block merged into one output segment, the later first: the
earlier one would dominate the later one and be dominated by it. -/
theorem no_reverse {G : ssa.verify.SegGraph} (runF : ssa.verify.build_segments f = ok G)
    (rowsF : RowsFit f.blocks.val)
    (reachDrop : ∀ b (hb : b < f.blocks.val.length) i (hi : i < f.blocks.val[b].instrs.val.length),
      edgeTotal (ex b i).out = 0 → (edgeOf f.blocks.val[b].instrs.val[i]).isSome →
      Reachable G (blockBase f b))
    {b : Nat} (hb : b < f.blocks.val.length) {iu j : Nat} (hij : iu ≤ j)
    (hj : j ≤ f.blocks.val[b].instrs.val.length)
    (hgo : eOff ex b iu = eOff ex b j)
    (hne : segOffset f.blocks.val[b].instrs.val iu ≠ segOffset f.blocks.val[b].instrs.val j)
    (dom : ∀ path, SegmentWalk G (blockBase f b + segOffset f.blocks.val[b].instrs.val iu) path →
      blockBase f b + segOffset f.blocks.val[b].instrs.val j ∈ path) : False := by
  have specF := build_segments_sound (so_instr_sum_lt rowsF) runF
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  have links := d.chain_rtg hb iu m hj hgo
  have domND : PathDom G (blockBase f b + segOffset f.blocks.val[b].instrs.val iu)
      (blockBase f b + segOffset f.blocks.val[b].instrs.val (iu + m)) := fun path hw => by
    obtain ⟨r', hs, hr'⟩ := rtg_backward (fun h => d.link_unique runF rowsF h) links hw
    exact hs.subset (List.mem_of_mem_head? (walk_head hr'))
  have reachN : Reachable G (blockBase f b + segOffset f.blocks.val[b].instrs.val iu) := by
    rcases Relation.ReflTransGen.cases_head links with eq | ⟨z, step, _⟩
    · exact absurd (by omega) hne
    · obtain ⟨b2, hb2, i2, hi2, h0, hed, hx2, _⟩ := step
      have hmono2 := segOffset_mono (instrs := f.blocks.val[b2].instrs.val) hi2.le
      rw [hx2]
      exact reach_intra specF hb2 (reachDrop b2 hb2 i2 hi2 h0 hed) _ hmono2
  exact PathDom.antisymm (by omega) dom domND reachN

end Emission

end BeamcProofs.Opt.Preserve
