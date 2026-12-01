import BeamcProofs.Ssa.VerifyDomBlocks
import BeamcProofs.Ssa.VerifyDomCertificate
import BeamcProofs.Ssa.VerifyDomDefinitions

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Ssa
open BeamcCore.Opt

def AllUsesOK (f : ssa.SsaFunction) (g : ssa.verify.SegGraph) (d : ssa.verify.DomInfo) : Prop :=
  ∀ b (hb : b.val < f.blocks.val.length),
    TermUsesOK g d b f.blocks.val[b.val] ∧
    ∀ i (hi : i.val < f.blocks.val[b.val].instrs.val.length),
      InstrUsesOK g d b i f.blocks.val[b.val].instrs.val[i.val]

theorem check_all_uses_sound (f : ssa.SsaFunction) (g : ssa.verify.SegGraph)
    (d : ssa.verify.DomInfo) (h : ssa.verify.check_all_uses f g d = ok 0#u8) : AllUsesOK f g d := by
  unfold ssa.verify.check_all_uses ssa.verify.check_all_uses_loop at h
  rw [c_ok] at h
  refine loop_ind _ (fun (z : Std.U8 × Std.Usize) => f.blocks.val.length - z.2.val)
    (fun z => z.1 = 0#u8 → ∀ b (hb : b.val < f.blocks.val.length), b.val < z.2.val →
      TermUsesOK g d b f.blocks.val[b.val] ∧
      ∀ i (hi : i.val < f.blocks.val[b.val].instrs.val.length),
        InstrUsesOK g d b i f.blocks.val[b.val].instrs.val[i.val])
    (fun e => e = 0#u8 → AllUsesOK f g d) ?_ _ _ (fun _ _ _ hb => by simp at hb) h rfl
  rintro ⟨e, k⟩ hinv
  simp only at hinv
  constructor
  · intro y hy
    simp only [ssa.verify.check_all_uses_loop.body] at hy
    split at hy
    · simp [bind_eq_ok] at hy
    · rename_i hge
      simp at hy
      subst y
      exact fun h0 b hb => hinv h0 b hb (by simp at hge; scalar_tac)
  · intro x' hx'
    simp only [ssa.verify.check_all_uses_loop.body] at hx'
    split at hx'
    · rename_i hlt
      have hk : k.val < f.blocks.val.length := by simp at hlt; scalar_tac
      rw [bind_eq_ok] at hx'; obtain ⟨e', he', hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨k', hk', hx'⟩ := hx'
      simp at hx'
      subst x'
      have hnext := add1_ok _ _ hk'
      refine ⟨fun h0 b hb hbk => ?_, by simp only; omega⟩
      have he0 : e = 0#u8 := by
        split at he'
        · rename_i he
          simpa only [c_ok] using he
        · have heq : e = e' := by simpa using he'
          exact heq.trans h0
      by_cases hbk' : b = k
      · subst b
        simp only [c_ok, he0, ↓reduceIte] at he'
        exact check_block_uses_sound f g d k hk (he'.trans (congrArg ok h0))
      · have hval : b.val ≠ k.val := fun heq => hbk' (UScalar.eq_of_val_eq heq)
        exact hinv he0 b hb (by simp only at hbk; omega)
    · simp at hx'

/-- An accepted function passed the numeric checks for every instruction and terminator
operand, with the specific graph, definition table, and intervals produced by the verifier. -/
theorem verify_dom_checks (f : ssa.SsaFunction) (h : ssa.verify.verify_code f = ok 0#u8) :
    ∃ g defs idom rpo pre post,
      ssa.verify.build_segments f = ok g ∧
      ssa.verify.collect_defs f g = ok (some defs) ∧
      ssa.verify.dominators g = ok (idom, rpo) ∧
      ssa.verify.dom_intervals (alloc.vec.Vec.deref idom) = ok (pre, post) ∧
      ssa.verify.check_dom_certificate g (alloc.vec.Vec.deref idom)
        (alloc.vec.Vec.deref pre) (alloc.vec.Vec.deref post) = ok true ∧
      AllUsesOK f g { def_node := defs.node, def_pos := defs.pos, pre, post } := by
  unfold ssa.verify.verify_code at h
  rw [bind_eq_ok] at h; obtain ⟨e, -, h⟩ := h
  split at h
  · rename_i hne
    simp at h
    exact (ne_ok_false hne h).elim
  · rw [bind_eq_ok] at h; obtain ⟨g, hg, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨o, ho, h⟩ := h
    cases o with
    | none => simp [ssa.verify.VERIFY_DEF_TWICE] at h
    | some defs =>
      rw [bind_eq_ok] at h; obtain ⟨⟨idom, rpo⟩, hd, h⟩ := h
      change Std.bind (ssa.verify.dom_intervals _) _ = ok 0#u8 at h
      rw [bind_eq_ok] at h; obtain ⟨⟨pre, post⟩, hi, h⟩ := h
      change Std.bind (ssa.verify.check_all_uses _ _ _) _ = ok 0#u8 at h
      rw [bind_eq_ok] at h; obtain ⟨e', he', h⟩ := h
      split at h
      · rename_i hne
        simp at h
        exact (ne_ok_false hne h).elim
      · rename_i he
        rw [eq_of_not_ne he] at he'
        change Std.bind (ssa.verify.check_dom_certificate _ _ _ _) _ = ok 0#u8 at h
        rw [bind_eq_ok] at h; obtain ⟨valid, hcert, h⟩ := h
        cases valid
        · simp [ssa.verify.VERIFY_DOM_CERTIFICATE] at h
        · exact ⟨g, defs, idom, rpo, pre, post, hg, ho, hd, hi, hcert, check_all_uses_sound _ _ _ he'⟩

/-- A definition segment is visited on every path to the use. A definition in the use
segment has an earlier instruction position. -/
def DefinitionPrecedes (f : ssa.SsaFunction) (g : ssa.verify.SegGraph)
    (d : ssa.verify.DomInfo) (v : ssa.ValId)
    (node : Std.U32) (pos : Std.I64) : Prop :=
  ∃ (hv : v.val < d.def_node.val.length) (hp : v.val < d.def_pos.val.length),
    let definition := d.def_node.val[v.val]
    SsaDefSite f g v.val definition d.def_pos.val[v.val] ∧
    (∀ path, SegmentWalk g node.val path → definition.val ∈ path) ∧
    (definition = node → d.def_pos.val[v.val].val < pos.val)

theorem checked_use_precedes_definition {f : ssa.SsaFunction} {g : ssa.verify.SegGraph}
    {d : ssa.verify.DomInfo} {v : ssa.ValId} {node : Std.U32} {pos : Std.I64}
    (hclosed : DomIntervalsClosed g d)
    (hdefs : DefTableSound { node := d.def_node, pos := d.def_pos } (SsaDefSite f g))
    (huse : CheckedUse d v node pos) : DefinitionPrecedes f g d v node pos := by
  obtain ⟨hv, hpaths, horder⟩ := checked_use_precedes_path hclosed huse
  have hlen : d.def_node.val.length = d.def_pos.val.length := hdefs.1
  have hp : v.val < d.def_pos.val.length := hlen ▸ hv
  have hmarked : d.def_node.val[v.val] ≠ ssa.verify.NONE := by
    obtain ⟨_, hm, _⟩ := huse
    exact hm
  exact ⟨hv, hp, hdefs.2 _ _ _ (List.getElem?_eq_getElem hv) (List.getElem?_eq_getElem hp) hmarked,
    hpaths, fun same => (horder same).2⟩

theorem instr_use_precedes_of_closed {f : ssa.SsaFunction} {g : ssa.verify.SegGraph}
    {d : ssa.verify.DomInfo} (hclosed : DomIntervalsClosed g d) (hall : AllUsesOK f g d)
    (hdefs : DefTableSound { node := d.def_node, pos := d.def_pos } (SsaDefSite f g))
    (b i : Std.Usize) (hb : b.val < f.blocks.val.length)
    (hi : i.val < f.blocks.val[b.val].instrs.val.length)
    (v : ssa.ValId) (operands : alloc.vec.Vec ssa.ValId)
    (hops : ssa.verify.instr_uses f.blocks.val[b.val].instrs.val[i.val] (alloc.vec.Vec.new _) = ok operands)
    (hv : v ∈ operands.val) :
    ∃ base segment node,
      alloc.vec.Vec.index_usize g.base b = ok base ∧
      ssa.verify.SegGraph.seg_of g b i = ok segment ∧ base + segment = ok node ∧
      DefinitionPrecedes f g d v node (UScalar.hcast .I64 i) := by
  obtain ⟨uses, base, segment, node, hused, hbase, hseg, hnode, hchecks⟩ := (hall b hb).2 i hi
  have he := Result.ok_injective (hused.symm.trans hops)
  subst uses
  exact ⟨base, segment, node, hbase, hseg, hnode,
    checked_use_precedes_definition hclosed hdefs (hchecks v hv)⟩

theorem term_use_precedes_of_closed {f : ssa.SsaFunction} {g : ssa.verify.SegGraph}
    {d : ssa.verify.DomInfo} (hclosed : DomIntervalsClosed g d) (hall : AllUsesOK f g d)
    (hdefs : DefTableSound { node := d.def_node, pos := d.def_pos } (SsaDefSite f g))
    (b : Std.Usize) (hb : b.val < f.blocks.val.length)
    (v : ssa.ValId) (operands : alloc.vec.Vec ssa.ValId)
    (hops : ssa.verify.term_uses f.blocks.val[b.val].term (alloc.vec.Vec.new _) = ok operands)
    (hv : v ∈ operands.val) :
    ∃ node, ssa.verify.term_node g f.blocks.val[b.val] b = ok node ∧
      DefinitionPrecedes f g d v node (UScalar.hcast .I64 (alloc.vec.Vec.len f.blocks.val[b.val].instrs)) := by
  obtain ⟨uses, node, hused, hnode, hchecks⟩ := (hall b hb).1
  have he := Result.ok_injective (hused.symm.trans hops)
  subst uses
  exact ⟨node, hnode, checked_use_precedes_definition hclosed hdefs (hchecks v hv)⟩

/-- Acceptance gives a replayable Euler tree for the verifier's segment graph and
definition table. Every checked use has its definition on every entry path, and
definitions within the same segment precede their uses strictly. -/
theorem verify_code_dom_sound (f : ssa.SsaFunction) (h : ssa.verify.verify_code f = ok 0#u8) :
    ∃ g defs d idom, ∃ (s : EulerLayout) (limit : Nat),
      ssa.verify.build_segments f = ok g ∧ ssa.verify.collect_defs f g = ok (some defs) ∧
      d.def_node = defs.node ∧ d.def_pos = defs.pos ∧
      LayoutFromArrays s idom d.pre.val d.post.val ∧ Nonempty (EulerReplay s limit) ∧
      DomIntervalsClosed g d ∧ AllUsesOK f g d ∧
      DefTableSound { node := d.def_node, pos := d.def_pos } (SsaDefSite f g) := by
  obtain ⟨g, defs, idom, _, pre, post, hg, hdef, _, _, hcert, huses⟩ := verify_dom_checks f h
  let d : ssa.verify.DomInfo := { def_node := defs.node, def_pos := defs.pos, pre, post }
  have hderef (v : alloc.vec.Vec Std.U32) : v.deref = v.slice := by
    rw [Slice.eq_iff, alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val]
  have hcheck : ssa.verify.check_dom_certificate g idom.slice d.pre.slice d.post.slice = ok true := by
    simpa only [hderef, d] using hcert
  obtain ⟨hc, s, limit, harrays, hr⟩ := check_dom_certificate_sound g idom.slice d hcheck
  have hdefs := collect_defs_sound f g defs hdef
  cases defs
  exact ⟨g, _, d, idom.val, s, limit, hg, hdef, rfl, rfl, harrays, hr, hc, huses, hdefs⟩

/-- For each operand of an accepted function, its SSA definition occurs on every
entry path to that use. Within a segment, the defining position is strictly earlier. -/
theorem verify_code_def_before_use (f : ssa.SsaFunction) (h : ssa.verify.verify_code f = ok 0#u8) :
    ∃ g d, ssa.verify.build_segments f = ok g ∧
      ∀ (b : Std.Usize) (hb : b.val < f.blocks.val.length),
      let block := f.blocks.val[b.val]
      (∀ v operands, ssa.verify.term_uses block.term (alloc.vec.Vec.new _) = ok operands →
        v ∈ operands.val → ∃ node, ssa.verify.term_node g block b = ok node ∧
          DefinitionPrecedes f g d v node (UScalar.hcast .I64 (alloc.vec.Vec.len block.instrs))) ∧
      (∀ (i : Std.Usize) (hi : i.val < block.instrs.val.length) v operands,
        ssa.verify.instr_uses block.instrs.val[i.val] (alloc.vec.Vec.new _) = ok operands →
        v ∈ operands.val → ∃ base segment node,
          alloc.vec.Vec.index_usize g.base b = ok base ∧ ssa.verify.SegGraph.seg_of g b i = ok segment ∧
          base + segment = ok node ∧ DefinitionPrecedes f g d v node (UScalar.hcast .I64 i)) := by
  obtain ⟨g, _, d, _, _, _, hg, _, _, _, _, _, hclosed, huses, hdefinitions⟩ := verify_code_dom_sound f h
  exact ⟨g, d, hg, fun b hb => ⟨term_use_precedes_of_closed hclosed huses hdefinitions b hb,
    fun i hi => instr_use_precedes_of_closed hclosed huses hdefinitions b i hb hi⟩⟩

end BeamcProofs.Ssa
