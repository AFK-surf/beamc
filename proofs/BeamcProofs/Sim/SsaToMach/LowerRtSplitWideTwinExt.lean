/-
L1 Ext port: the rows of the two twin programs under the full-form translation (`programExt`).
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideTwin
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideExtCongr

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.TwinExt

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open Twin LinkCongr ExtCongr

open private placeFunctions from BeamcProofs.Opt.Extracted.CoreToFullSsa

theorem bodyExt_link_congr {l1 l2 : Link} (a : LinkAgree l1 l2) (ctx : ExtCtx) (f : ssa.SsaFunction)
    (base : Nat) (entry : List ssa.ValId) (resume : Option Edge) :
    ∀ is : List ssa.SsaInstr, bodyExt ctx f base entry l2 resume is = bodyExt ctx f base entry l1 resume is
  | [] => rfl
  | i :: rest => by
    simp only [bodyExt, instrExt_link_congr a, bodyExt_link_congr a ctx f base entry resume rest]

theorem functionExt_link_congr {l1 l2 : Link} (a : LinkAgree l1 l2) (ctx : ExtCtx) (f : ssa.SsaFunction)
    (base : Nat) : functionExt ctx f base l2 = functionExt ctx f base l1 := by
  simp only [functionExt, blockExt, bodyExt_link_congr a, termBlockExt_link_congr a]

theorem ctx_eq {g u : ssa.SsaFunction} {pg pu : ssa.SsaProgram} (t : TwinProgs g u pg pu)
    (atoms : pu.atom_table = pg.atom_table) : ExtCtx.ofProgram pu = ExtCtx.ofProgram pg := by
  simp only [ExtCtx.ofProgram, atoms, t.records, literalTable_congr t.literals t.records]

/-- **The rows of the twin `programExt`s**: equal outside the twin placement, and inside it the
rows of `g`'s and `u`'s full-form code at the same base. -/
theorem blocks {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {g u : ssa.SsaFunction} {pg pu : ssa.SsaProgram} (t : TwinProgs g u pg pu)
    (atoms : pu.atom_table = pg.atom_table)
    {external : FullMachine.Exports} {T U : FullSsa.Program}
    (hT : programExt pg external funIndex = some T) (hU : programExt pu external funIndex = some U) (m pc : Nat) :
    (U.blocks m)[pc]? = (T.blocks m)[pc]? ∨
      ∃ base arrT arrU, (g, base) ∈ moduleLayout pg m ∧ (u, base) ∈ moduleLayout pu m ∧ base ≤ pc ∧
        functionExt (.ofProgram pg) g base (programLink pg funIndex) = some arrT ∧
        functionExt (.ofProgram pg) u base (programLink pg funIndex) = some arrU ∧
        (T.blocks m)[pc]? = arrT[pc - base]? ∧ (U.blocks m)[pc]? = arrU[pc - base]? := by
  rw [programExt_eq_with] at hT hU
  have sizeT := programWith_module_size extMember_sized hT m
  have sizeU := programWith_module_size extMember_sized hU m
  have sameSize : (U.blocks m).size = (T.blocks m).size := by
    rw [sizeT, sizeU]
    obtain ⟨L, i, hg, hu⟩ := t.list
    unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.layoutFunctions
    rw [hg, hu]
    exact twin_placedEnd t.fns (twin_filter t.fns m (twin_set L i)) 0
  cases hread : (T.blocks m)[pc]? with
  | none =>
    left
    have : (T.blocks m).size ≤ pc := by
      by_contra lt; simp [Array.getElem?_eq_getElem (by omega : pc < (T.blocks m).size)] at hread
    exact Array.getElem?_eq_none (by omega)
  | some actual =>
    obtain ⟨a, base, rows, -, amod, placed, lowered, within, atOffset⟩ := programWith_pc_origin
      extMember_sized hT hread
    obtain ⟨⟨b, base'⟩, placedU, r, e⟩ := forall₂_mem_left (t.layout m) (a, base) placed
    simp only at r e
    subst e
    have bmod : b.mod_atom.val = m := by
      rcases r with rfl | ⟨rfl, rfl⟩
      · exact amod
      · rw [t.fns.mod]; exact amod
    have inU : b ∈ pu.functions.val := by
      unfold moduleLayout at placedU
      exact (List.mem_filter.mp (placed_mem placedU)).1
    have atU : ModuleFunctionAt pu b base := by
      unfold ModuleFunctionAt; rw [bmod]; exact placedU
    obtain ⟨rowsU, loweredU, readU⟩ := programWith_function_at extMember_sized hU inU atU
    rw [bmod] at readU
    have sizes : rowsU.size = rows.size := by
      have s1 := extMember_sized _ _ _ _ _ lowered
      have s2 := extMember_sized _ _ _ _ _ loweredU
      rw [twin_blockPc t.fns r base] at s2
      omega
    have off : pc - base < rows.size := (Array.getElem?_eq_some_iff.mp atOffset).1
    have hU' : (U.blocks m)[pc]? = rowsU[pc - base]? := by
      have := readU (pc - base) (by omega)
      rwa [Nat.add_sub_cancel' within] at this
    simp only [extMember] at lowered loweredU
    rw [functionExt_link_congr t.link, ctx_eq t atoms] at loweredU
    rcases r with rfl | ⟨rfl, rfl⟩
    · left
      have : rowsU = rows := Option.some.inj (loweredU.symm.trans lowered)
      rw [hU', this]
      exact atOffset
    · right
      exact ⟨base, rows, rowsU, placed, placedU, within, lowered, loweredU, atOffset.symm, hU'⟩

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.TwinExt
