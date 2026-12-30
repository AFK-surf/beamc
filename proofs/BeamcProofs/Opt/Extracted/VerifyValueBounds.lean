import BeamcProofs.Opt.Extracted.VerifyDefinitionTable
import BeamcProofs.Ssa.VerifyBuildSegments
/-
  Value-id bounds read off the SSA verifier.

  Parameters and destinations are bounded by the definition table
  (`VerifyDefinitionTable`). Every operand has a checked definition row in the
  same table, so operands are bounded too.
-/

namespace BeamcProofs.Opt.Extracted.VerifyBounds

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)

/-! ### 1. Operand lists against the verifier's use lists -/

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

/-- Values read by a terminator in `CoreToFullSsa.term`, in the shape the
production stages use. -/
def termOperands : ssa.SsaTerm → List ssa.ValId
  | .Return vals | .Jump _ vals | .TailCallDirect _ vals | .TailCallBif _ _ vals => vals.val
  | .Branch c _ ys _ ns => c :: ys.val ++ ns.val
  | .TailCallFun fn vals => fn :: vals.val
  | .TailCallApply m f vals => m :: f :: vals.val
  | _ => []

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

/-! ### 2. Bounds for every value of an accepted function -/

/-- In a function accepted by `ssa.verify.verify_code`, every destination and
operand of every instruction names a slot of `val_types`. -/
theorem verify_code_instr_bounds {f : ssa.SsaFunction}
    (hverify : ssa.verify.verify_code f = ok 0#u8) :
    ∀ b ins, b ∈ f.blocks.val → ins ∈ b.instrs.val →
      (∀ v ∈ CoreToFullSsa.instrDests ins, v.val < f.val_types.val.length) ∧
      (∀ v ∈ CoreToFullSsa.instrOperands ins, v.val < f.val_types.val.length) := by
  obtain ⟨g, defs, d, _, _, _, _, hdef, hnode, _, _, _, hclosed, hall, hsound⟩ :=
    verify_code_dom_sound f hverify
  obtain ⟨hlen, hdests⟩ := collect_defs_bound hdef
  intro blk ins hblk hins
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hblk
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hins
  refine ⟨hdests b _ (List.getElem?_eq_getElem hb) i _ (List.getElem?_eq_getElem hi), ?_⟩
  intro v hv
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
  obtain ⟨uses, _, _, _, hused, _, _, _, _⟩ := (hall bU hbU).2 iU hiU
  have hused' : ssa.verify.instr_uses (f.blocks.val[b]'hb).instrs.val[i] (alloc.vec.Vec.new _) =
      ok uses := by
    simpa only [hbv, hiv] using hused
  obtain ⟨_, _, node, _, _, _, hprec⟩ := instr_use_precedes_of_closed hclosed hall hsound bU iU hbU hiU
    v uses (by simpa only [hbv, hiv] using hused') (operands_mem_uses hused' v hv)
  obtain ⟨hvlt, _⟩ := hprec
  rw [hnode] at hvlt
  omega

/-- In a function accepted by `ssa.verify.verify_code`, every block parameter,
instruction destination, instruction operand and terminator operand names a
slot of `val_types`. -/
theorem verify_code_value_bounds {f : ssa.SsaFunction}
    (hverify : ssa.verify.verify_code f = ok 0#u8) :
    ∀ blk ∈ f.blocks.val,
      (∀ v ∈ blk.params.val, v.val < f.val_types.val.length) ∧
      (∀ ins ∈ blk.instrs.val,
        (∀ v ∈ CoreToFullSsa.instrDests ins, v.val < f.val_types.val.length) ∧
        (∀ v ∈ CoreToFullSsa.instrOperands ins, v.val < f.val_types.val.length)) ∧
      (∀ v ∈ termOperands blk.term, v.val < f.val_types.val.length) := by
  obtain ⟨g, defs, d, _, _, _, _, hdef, hnode, _, _, _, hclosed, hall, hsound⟩ :=
    verify_code_dom_sound f hverify
  obtain ⟨hlen, _⟩ := collect_defs_bound hdef
  intro blk hblk
  refine ⟨?_, fun ins hins => verify_code_instr_bounds hverify blk ins hblk hins, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hblk
    exact collect_defs_params hdef b _ (List.getElem?_eq_getElem hb)
  · intro v hv
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hblk
    have hbBound : b < 2 ^ UScalarTy.Usize.numBits := by
      have := f.blocks.property; scalar_tac
    let bU : Std.Usize := UScalar.ofNatCore b hbBound
    have hbv : bU.val = b := UScalar.ofNatCore_val_eq hbBound
    have hbU : bU.val < f.blocks.val.length := hbv ▸ hb
    obtain ⟨uses, _, hused, _, _⟩ := (hall bU hbU).1
    have hused' : ssa.verify.term_uses (f.blocks.val[b]'hb).term (alloc.vec.Vec.new _) = ok uses := by
      simpa only [hbv] using hused
    obtain ⟨_, _, hprec⟩ := term_use_precedes_of_closed hclosed hall hsound bU hbU v uses
      (by simpa only [hbv] using hused') (term_operands_mem_uses hused' v hv)
    obtain ⟨hvlt, _⟩ := hprec
    rw [hnode] at hvlt
    omega

/-- The verifier's own use lists of an accepted function: each is computed
successfully and names only slots of `val_types`. -/
theorem verify_code_use_lists {f : ssa.SsaFunction}
    (hverify : ssa.verify.verify_code f = ok 0#u8) :
    ∀ blk ∈ f.blocks.val,
      (∀ ins ∈ blk.instrs.val, ∃ uses, ssa.verify.instr_uses ins (alloc.vec.Vec.new _) = ok uses ∧
        ∀ v ∈ uses.val, v.val < f.val_types.val.length) ∧
      (∃ uses, ssa.verify.term_uses blk.term (alloc.vec.Vec.new _) = ok uses ∧
        ∀ v ∈ uses.val, v.val < f.val_types.val.length) := by
  obtain ⟨g, defs, d, _, _, _, _, hdef, hnode, _, _, _, hclosed, hall, hsound⟩ :=
    verify_code_dom_sound f hverify
  obtain ⟨hlen, _⟩ := collect_defs_bound hdef
  intro blk hblk
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hblk
  have hbBound : b < 2 ^ UScalarTy.Usize.numBits := by
    have := f.blocks.property; scalar_tac
  let bU : Std.Usize := UScalar.ofNatCore b hbBound
  have hbv : bU.val = b := UScalar.ofNatCore_val_eq hbBound
  have hbU : bU.val < f.blocks.val.length := hbv ▸ hb
  refine ⟨fun ins hins => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hins
    have hiBound : i < 2 ^ UScalarTy.Usize.numBits := by
      have := (f.blocks.val[b]'hb).instrs.property; scalar_tac
    let iU : Std.Usize := UScalar.ofNatCore i hiBound
    have hiv : iU.val = i := UScalar.ofNatCore_val_eq hiBound
    have hiU : iU.val < (f.blocks.val[bU.val]'hbU).instrs.val.length := by
      simp only [hbv, hiv]; exact hi
    obtain ⟨uses, _, _, _, hused, _, _, _, _⟩ := (hall bU hbU).2 iU hiU
    have hused' : ssa.verify.instr_uses (f.blocks.val[b]'hb).instrs.val[i] (alloc.vec.Vec.new _) =
        ok uses := by
      simpa only [hbv, hiv] using hused
    refine ⟨uses, hused', fun v hv => ?_⟩
    obtain ⟨_, _, node, _, _, _, hprec⟩ := instr_use_precedes_of_closed hclosed hall hsound bU iU hbU hiU
      v uses (by simpa only [hbv, hiv] using hused') hv
    obtain ⟨hvlt, _⟩ := hprec
    rw [hnode] at hvlt
    omega
  · obtain ⟨uses, _, hused, _, _⟩ := (hall bU hbU).1
    have hused' : ssa.verify.term_uses (f.blocks.val[b]'hb).term (alloc.vec.Vec.new _) = ok uses := by
      simpa only [hbv] using hused
    refine ⟨uses, hused', fun v hv => ?_⟩
    obtain ⟨_, _, hprec⟩ := term_use_precedes_of_closed hclosed hall hsound bU hbU v uses
      (by simpa only [hbv] using hused') hv
    obtain ⟨hvlt, _⟩ := hprec
    rw [hnode] at hvlt
    omega

end BeamcProofs.Opt.Extracted.VerifyBounds
