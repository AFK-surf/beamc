import BeamcProofs.Opt.Extracted.VerifyValueBounds
import BeamcProofs.Ssa.VerifyDom
import BeamcProofs.Ssa.VerifyReds
/-
  `VerifiedFacts`: what the optimizer's proofs read off `ssa.verify.verify_code`.

  The facts are the verifier's own executable results (segment graph, definition table, the
  use lists it enumerates) plus *path* dominance: the definition of every enumerated use lies
  on every entry walk of the segment graph to the use (`Precedes`, the shape of
  `Ssa.DefinitionPrecedes`). No dominator tree or interval array is kept; the reduction
  ranking `PosCert` is an existential witness. A pass preserves the facts by path reasoning
  on its output's segment graph, never by rebuilding a dominance certificate or rerunning
  `ssa.verify.dominators` / Kahn.

  The consumers of `verify_code` read: `Ssa.verify_dom_checks` (the segment graph, the
  definition table, and that the use lists enumerate), `Ssa.verify_code_def_before_use`
  (path dominance), `Ssa.verify_code_dom_sound` (through `DefTableSound` and the use checks),
  `Ssa.verify_struct`, `Ssa.verify_code_reds`, `Ssa.verify_code_blocks_bound`,
  `VerifyBounds.verify_code_{instr,value}_bounds`, `VerifyBounds.verify_code_use_lists` and
  `Gvn.verified_entry`. The entry points below give each of those from `VerifiedFacts`;
  moving the consumers onto them is a later change (they still take `verify_code`).
  Three bridges (`TcoVerifyBridge`, `UnboxIntsVerifyBridge`, `UnboxFloatsVerifyBridge`) read
  the interval closure itself; every property they use has a path counterpart.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open BeamcProofs.Opt.Extracted.VerifyBounds (extend_val collect_defs_bound collect_defs_params termOperands)

/-- A use of `v` at segment `node`, position `pos`: the table places `v` at a real definition
site whose segment lies on every entry walk to `node`, and strictly before `pos` when that
segment is `node` itself. This is `Ssa.DefinitionPrecedes` over a definition table. -/
def Precedes (f : ssa.SsaFunction) (g : ssa.verify.SegGraph) (defs : ssa.verify.Defs)
    (v : ssa.ValId) (node : Std.U32) (pos : Std.I64) : Prop :=
  ∃ (hv : v.val < defs.node.val.length) (hp : v.val < defs.pos.val.length),
    SsaDefSite f g v.val defs.node.val[v.val] defs.pos.val[v.val] ∧
    (∀ path, SegmentWalk g node.val path → defs.node.val[v.val].val ∈ path) ∧
    (defs.node.val[v.val] = node → defs.pos.val[v.val].val < pos.val)

theorem precedes_iff {f : ssa.SsaFunction} {g : ssa.verify.SegGraph} {d : ssa.verify.DomInfo}
    {v : ssa.ValId} {node : Std.U32} {pos : Std.I64} :
    DefinitionPrecedes f g d v node pos ↔
      Precedes f g { node := d.def_node, pos := d.def_pos } v node pos := Iff.rfl

/-- The uses of a terminator, enumerated and preceded by their definitions. -/
def TermPrecedes (f : ssa.SsaFunction) (g : ssa.verify.SegGraph) (defs : ssa.verify.Defs)
    (b : Std.Usize) (blk : ssa.SsaBlock) : Prop :=
  ∃ uses node,
    ssa.verify.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok uses ∧
    ssa.verify.term_node g blk b = ok node ∧
    ∀ v ∈ uses.val, Precedes f g defs v node (UScalar.hcast .I64 (alloc.vec.Vec.len blk.instrs))

/-- The uses of an instruction, enumerated and preceded by their definitions. -/
def InstrPrecedes (f : ssa.SsaFunction) (g : ssa.verify.SegGraph) (defs : ssa.verify.Defs)
    (b i : Std.Usize) (ins : ssa.SsaInstr) : Prop :=
  ∃ uses base seg node,
    ssa.verify.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses ∧
    alloc.vec.Vec.index_usize g.base b = ok base ∧
    ssa.verify.SegGraph.seg_of g b i = ok seg ∧ base + seg = ok node ∧
    ∀ v ∈ uses.val, Precedes f g defs v node (UScalar.hcast .I64 i)

/-- Every use the verifier enumerates is preceded by its definition. -/
def UsesPrecede (f : ssa.SsaFunction) (g : ssa.verify.SegGraph) (defs : ssa.verify.Defs) : Prop :=
  ∀ (b : Std.Usize) (hb : b.val < f.blocks.val.length),
    TermPrecedes f g defs b f.blocks.val[b.val] ∧
    ∀ (i : Std.Usize) (hi : i.val < f.blocks.val[b.val].instrs.val.length),
      InstrPrecedes f g defs b i f.blocks.val[b.val].instrs.val[i.val]

/-- The verifier's segment graph and definition table, with path dominance of every use. -/
def DomFacts (f : ssa.SsaFunction) : Prop :=
  ∃ g defs, ssa.verify.build_segments f = ok g ∧ ssa.verify.collect_defs f g = ok (some defs) ∧
    DefTableSound defs (SsaDefSite f g) ∧ UsesPrecede f g defs

/-- Everything the optimizer's proofs use from `verify_code f = ok 0#u8`. -/
structure VerifiedFacts (f : ssa.SsaFunction) : Prop where
  struct : StructOK f
  blocks : f.blocks.val.length < 2 ^ 32
  reds : ∃ pos : List Std.U32, PosCert f pos
  dom : DomFacts f

theorem domFacts_of_verify {f : ssa.SsaFunction} (h : ssa.verify.verify_code f = ok 0#u8) :
    DomFacts f := by
  obtain ⟨g, defs, d, _, _, _, hg, hdef, hnode, hpos, _, _, hclosed, hall, hsound⟩ :=
    verify_code_dom_sound f h
  obtain ⟨dn, dp, pre, post⟩ := d
  simp only at hnode hpos
  subst hnode hpos
  refine ⟨g, defs, hg, hdef, hsound, fun b hb => ⟨?_, fun i hi => ?_⟩⟩
  · obtain ⟨uses, node, hu, hn, hc⟩ := (hall b hb).1
    exact ⟨uses, node, hu, hn, fun v hv => checked_use_precedes_definition hclosed hsound (hc v hv)⟩
  · obtain ⟨uses, base, seg, node, hu, hbase, hseg, hn, hc⟩ := (hall b hb).2 i hi
    exact ⟨uses, base, seg, node, hu, hbase, hseg, hn,
      fun v hv => checked_use_precedes_definition hclosed hsound (hc v hv)⟩

/-- An accepted function has the facts. -/
theorem VerifiedFacts.of_verify {f : ssa.SsaFunction} (h : ssa.verify.verify_code f = ok 0#u8) :
    VerifiedFacts f where
  struct := verify_struct f h
  blocks := verify_code_blocks_bound h
  reds := verify_code_reds f h
  dom := domFacts_of_verify h

/-! ### The consumers' entry points, from the facts -/

/-- What the consumers of `Ssa.verify_dom_checks` read: the segment graph, the definition
table, and that the verifier's use lists enumerate. -/
theorem dom_checks_of_facts {f : ssa.SsaFunction} (h : VerifiedFacts f) :
    ∃ g defs,
      ssa.verify.build_segments f = ok g ∧
      ssa.verify.collect_defs f g = ok (some defs) ∧
      ∀ (b : Std.Usize) (hb : b.val < f.blocks.val.length),
        (∃ uses, ssa.verify.term_uses f.blocks.val[b.val].term (alloc.vec.Vec.new _) = ok uses) ∧
        ∀ (i : Std.Usize) (hi : i.val < f.blocks.val[b.val].instrs.val.length),
          ∃ uses, ssa.verify.instr_uses f.blocks.val[b.val].instrs.val[i.val]
            (alloc.vec.Vec.new _) = ok uses := by
  obtain ⟨g, defs, hg, hdef, _, huses⟩ := h.dom
  refine ⟨g, defs, hg, hdef, fun b hb => ⟨?_, fun i hi => ?_⟩⟩
  · obtain ⟨uses, _, hu, _⟩ := (huses b hb).1
    exact ⟨uses, hu⟩
  · obtain ⟨uses, _, _, _, hu, _⟩ := (huses b hb).2 i hi
    exact ⟨uses, hu⟩

/-- `Ssa.verify_code_def_before_use`, from the facts. The `DomInfo` it returns carries the
definition table only: its interval arrays `pre` / `post` are empty, so callers must not read
dominance intervals from it (`DefinitionPrecedes` does not). -/
theorem def_before_use_of_facts {f : ssa.SsaFunction} (h : VerifiedFacts f) :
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
  obtain ⟨g, defs, hg, _, _, huses⟩ := h.dom
  let d : ssa.verify.DomInfo :=
    ⟨defs.node, defs.pos, alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new Std.U32⟩
  refine ⟨g, d, hg, fun b hb => ⟨?_, fun i hi => ?_⟩⟩
  · intro v operands hops hv
    obtain ⟨uses, node, hu, hn, hp⟩ := (huses b hb).1
    obtain rfl := Result.ok_injective (hu.symm.trans hops)
    exact ⟨node, hn, hp v hv⟩
  · intro v operands hops hv
    obtain ⟨uses, base, seg, node, hu, hbase, hseg, hn, hp⟩ := (huses b hb).2 i hi
    obtain rfl := Result.ok_injective (hu.symm.trans hops)
    exact ⟨base, seg, node, hbase, hseg, hn, hp v hv⟩

theorem entry_of_facts {f : ssa.SsaFunction} (h : VerifiedFacts f) :
    ∃ entry, f.blocks.val.head? = some entry ∧ entry.params.val.length = f.param_types.val.length := by
  obtain ⟨⟨h0, _, hlen, hty, _⟩, _⟩ := h.struct
  refine ⟨f.blocks.val[0], ?_, by omega⟩
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0]

/-! ### Value-id bounds (as `VerifyBounds`, from the facts) -/

private theorem operands_mem_uses {ins : ssa.SsaInstr} {uses : alloc.vec.Vec ssa.ValId}
    (h : ssa.verify.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses) :
    ∀ u ∈ CoreToFullSsa.instrOperands ins, u ∈ uses.val := by
  intro u hu
  cases ins <;> simp only [ssa.verify.instr_uses, CoreToFullSsa.instrOperands] at h hu
  all_goals solve
    | (simp at hu)
    | (have := push_ok _ _ _ h; rw [this]; simp [alloc.vec.Vec.new]; simp at hu; exact hu)
    | (have := extend_val _ _ h; rw [this]; simp [alloc.vec.Vec.new, alloc.vec.Vec.deref, hu])
    | (rw [bind_eq_ok] at h; obtain ⟨o1, h1, h2⟩ := h
       have hv1 := push_ok _ _ _ h1; have hv2 := push_ok _ _ _ h2
       rw [hv2, hv1]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
       rcases hu with rfl | rfl <;> simp [alloc.vec.Vec.new])
    | (rw [bind_eq_ok] at h; obtain ⟨o1, h1, h2⟩ := h
       have hv1 := push_ok _ _ _ h1; have hv2 := extend_val _ _ h2
       rw [hv2, hv1]; simp only [List.mem_cons] at hu
       rcases hu with rfl | hmem <;> simp [alloc.vec.Vec.new, alloc.vec.Vec.deref, *])
    | (rw [bind_eq_ok] at h; obtain ⟨o1, h1, h⟩ := h
       rw [bind_eq_ok] at h; obtain ⟨o2, h2, h3⟩ := h
       have hv1 := push_ok _ _ _ h1; have hv2 := push_ok _ _ _ h2
       have hv3 := extend_val _ _ h3
       rw [hv3, hv2, hv1]; simp only [List.mem_cons] at hu
       rcases hu with rfl | rfl | hmem <;> simp [alloc.vec.Vec.new, alloc.vec.Vec.deref, *])

private theorem term_operands_mem_uses {tm : ssa.SsaTerm} {uses : alloc.vec.Vec ssa.ValId}
    (h : ssa.verify.term_uses tm (alloc.vec.Vec.new ssa.ValId) = ok uses) :
    ∀ u ∈ termOperands tm, u ∈ uses.val := by
  intro u hu
  cases tm <;> simp only [ssa.verify.term_uses, termOperands] at h hu
  all_goals solve
    | (simp at hu)
    | (have := extend_val _ _ h; rw [this]; simp [alloc.vec.Vec.new, alloc.vec.Vec.deref, hu])
    | (rw [bind_eq_ok] at h; obtain ⟨o1, h1, h2⟩ := h
       have hv1 := push_ok _ _ _ h1; have hv2 := extend_val _ _ h2
       rw [hv2, hv1]; simp only [List.mem_cons] at hu
       rcases hu with rfl | hmem <;> simp [alloc.vec.Vec.new, alloc.vec.Vec.deref, *])
    | (rw [bind_eq_ok] at h; obtain ⟨o1, h1, h⟩ := h
       rw [bind_eq_ok] at h; obtain ⟨o2, h2, h3⟩ := h
       have hv1 := push_ok _ _ _ h1; have hv2 := push_ok _ _ _ h2
       have hv3 := extend_val _ _ h3
       rw [hv3, hv2, hv1]; simp only [List.mem_cons] at hu
       rcases hu with rfl | rfl | hmem <;> simp [alloc.vec.Vec.new, alloc.vec.Vec.deref, *])
    | (rw [bind_eq_ok] at h; obtain ⟨o1, h1, h⟩ := h
       rw [bind_eq_ok] at h; obtain ⟨o2, h2, h3⟩ := h
       have hv1 := push_ok _ _ _ h1; have hv2 := extend_val _ _ h2
       have hv3 := extend_val _ _ h3
       rw [hv3, hv2, hv1]; simp only [List.mem_cons, List.mem_append] at hu
       rcases hu with (rfl | hmem) | hmem <;> simp [alloc.vec.Vec.new, alloc.vec.Vec.deref, *])


/-- Each instruction's verifier use list enumerates, within `val_types`. -/
theorem facts_instr_uses {f : ssa.SsaFunction} (h : VerifiedFacts f) {b i : Nat}
    (hb : b < f.blocks.val.length) (hi : i < f.blocks.val[b].instrs.val.length) :
    ∃ uses, ssa.verify.instr_uses f.blocks.val[b].instrs.val[i] (alloc.vec.Vec.new _) = ok uses ∧
      ∀ v ∈ uses.val, v.val < f.val_types.val.length := by
  obtain ⟨g, defs, _, hdef, _, huses⟩ := h.dom
  obtain ⟨hlen, _⟩ := collect_defs_bound hdef
  have hbBound : b < 2 ^ UScalarTy.Usize.numBits := by
    have := f.blocks.property; scalar_tac
  have hiBound : i < 2 ^ UScalarTy.Usize.numBits := by
    have := (f.blocks.val[b]'hb).instrs.property; scalar_tac
  let bU : Std.Usize := UScalar.ofNatCore b hbBound
  let iU : Std.Usize := UScalar.ofNatCore i hiBound
  have hbv : bU.val = b := UScalar.ofNatCore_val_eq hbBound
  have hiv : iU.val = i := UScalar.ofNatCore_val_eq hiBound
  have hbU : bU.val < f.blocks.val.length := hbv ▸ hb
  have hiU : iU.val < (f.blocks.val[bU.val]'hbU).instrs.val.length := by
    simp only [hbv, hiv]; exact hi
  obtain ⟨uses, _, _, _, hused, _, _, _, hp⟩ := (huses bU hbU).2 iU hiU
  refine ⟨uses, by simpa only [hbv, hiv] using hused, fun v hv => ?_⟩
  obtain ⟨hvlt, _⟩ := hp v hv
  omega

/-- Each terminator's verifier use list enumerates, within `val_types`. -/
theorem facts_term_uses {f : ssa.SsaFunction} (h : VerifiedFacts f) {b : Nat}
    (hb : b < f.blocks.val.length) :
    ∃ uses, ssa.verify.term_uses f.blocks.val[b].term (alloc.vec.Vec.new _) = ok uses ∧
      ∀ v ∈ uses.val, v.val < f.val_types.val.length := by
  obtain ⟨g, defs, _, hdef, _, huses⟩ := h.dom
  obtain ⟨hlen, _⟩ := collect_defs_bound hdef
  have hbBound : b < 2 ^ UScalarTy.Usize.numBits := by
    have := f.blocks.property; scalar_tac
  let bU : Std.Usize := UScalar.ofNatCore b hbBound
  have hbv : bU.val = b := UScalar.ofNatCore_val_eq hbBound
  have hbU : bU.val < f.blocks.val.length := hbv ▸ hb
  obtain ⟨uses, _, hused, _, hp⟩ := (huses bU hbU).1
  refine ⟨uses, by simpa only [hbv] using hused, fun v hv => ?_⟩
  obtain ⟨hvlt, _⟩ := hp v hv
  omega

/-- In a function with the facts, every destination and operand of every instruction names a
slot of `val_types`. -/
theorem instr_bounds_of_facts {f : ssa.SsaFunction}
    (hfacts : VerifiedFacts f) :
    ∀ b ins, b ∈ f.blocks.val → ins ∈ b.instrs.val →
      (∀ v ∈ CoreToFullSsa.instrDests ins, v.val < f.val_types.val.length) ∧
      (∀ v ∈ CoreToFullSsa.instrOperands ins, v.val < f.val_types.val.length) := by
  obtain ⟨g, defs, _, hdef, _, _⟩ := hfacts.dom
  obtain ⟨_, hdests⟩ := collect_defs_bound hdef
  intro blk ins hblk hins
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hblk
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hins
  refine ⟨hdests b _ (List.getElem?_eq_getElem hb) i _ (List.getElem?_eq_getElem hi), ?_⟩
  obtain ⟨uses, hused, hlt⟩ := facts_instr_uses hfacts hb hi
  exact fun v hv => hlt v (operands_mem_uses hused v hv)

/-- In a function with the facts, every block parameter, instruction destination,
instruction operand and terminator operand names a slot of `val_types`. -/
theorem value_bounds_of_facts {f : ssa.SsaFunction}
    (hfacts : VerifiedFacts f) :
    ∀ blk ∈ f.blocks.val,
      (∀ v ∈ blk.params.val, v.val < f.val_types.val.length) ∧
      (∀ ins ∈ blk.instrs.val,
        (∀ v ∈ CoreToFullSsa.instrDests ins, v.val < f.val_types.val.length) ∧
        (∀ v ∈ CoreToFullSsa.instrOperands ins, v.val < f.val_types.val.length)) ∧
      (∀ v ∈ termOperands blk.term, v.val < f.val_types.val.length) := by
  obtain ⟨g, defs, _, hdef, _, _⟩ := hfacts.dom
  intro blk hblk
  refine ⟨?_, fun ins hins => instr_bounds_of_facts hfacts blk ins hblk hins, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hblk
    exact collect_defs_params hdef b _ (List.getElem?_eq_getElem hb)
  · obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hblk
    obtain ⟨uses, hused, hlt⟩ := facts_term_uses hfacts hb
    exact fun v hv => hlt v (term_operands_mem_uses hused v hv)

/-- The verifier's own use lists of a function with the facts: each is computed successfully
and names only slots of `val_types`. -/
theorem use_lists_of_facts {f : ssa.SsaFunction}
    (hfacts : VerifiedFacts f) :
    ∀ blk ∈ f.blocks.val,
      (∀ ins ∈ blk.instrs.val, ∃ uses, ssa.verify.instr_uses ins (alloc.vec.Vec.new _) = ok uses ∧
        ∀ v ∈ uses.val, v.val < f.val_types.val.length) ∧
      (∃ uses, ssa.verify.term_uses blk.term (alloc.vec.Vec.new _) = ok uses ∧
        ∀ v ∈ uses.val, v.val < f.val_types.val.length) := by
  intro blk hblk
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hblk
  refine ⟨fun ins hins => ?_, facts_term_uses hfacts hb⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hins
  exact facts_instr_uses hfacts hb hi

end BeamcProofs.Opt.Preserve
