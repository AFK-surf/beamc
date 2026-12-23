/-
# The Bridge, step 4: `check_row` and `check_block`

The extracted `check_row` returning `ok (Ok ())` implies the mirror's `checkRow` on `absFx`;
`check_block` accepting a block implies the mirror's `checkBlock`. The loops are in
`CertBridge.lean`, the seven row checks in `CertBridgeRows.lean`.
-/
import BeamcProofs.Sim.F0.CertBridgeRows
import BeamcProofs.Sim.F0.CertBridgeLit
import BeamcProofs.Sim.F0.CertBridgeCons
import BeamcProofs.Sim.F0.CertBridgeCmp

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.CertBridge

open beamc_core BeamcProofs.Spec
open BeamcCore.Opt
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck
open MachEv MachRel
open BeamcCore.MachVerify
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok add1_ok)
open Result

noncomputable section

variable {x : RFx} {arch : Arch}

/-- `uses_term_ok`. -/
theorem uses_term_ok_ok (asc : RowsAscending x) {i : Usize} {t : ssa.SsaTerm} {b : Bool}
    (h : mach_verify.cert.uses_term_ok x i t = .ok b) :
    b = usesTermOk (absFx x arch) i.val t := by
  cases t <;> simp only [mach_verify.cert.uses_term_ok, usesTermOk] at h ⊢
  all_goals first
    | exact (Result.ok_injective h).symm
    | (rw [all_located_ok (arch := arch) asc h, BeamcProofs.Ssa.deref_val])
    | skip
  case Raise cls reason =>
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    have hl := loc_ok' (arch := arch) asc ho
    rw [← Result.ok_injective h, ← hl]
    cases o <;> rfl
  case Switch v kind cases d da =>
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    rw [← loc_ok' (arch := arch) asc ho]
    cases o with
    | none =>
      rw [ite_eq_right (by simp [core.option.Option.is_some])] at h
      rw [← Result.ok_injective h]; rfl
    | some l =>
      rw [ite_eq_left (by simp [core.option.Option.is_some])] at h
      obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
      have hb1' := all_located_ok (arch := arch) asc hb1
      rw [BeamcProofs.Ssa.deref_val] at hb1'
      rw [← hb1']
      cases b1
      · rw [ite_eq_right Bool.false_ne_true] at h
        rw [← Result.ok_injective h]; rfl
      · rw [ite_eq_left rfl] at h
        rw [cases_located_ok (arch := arch) asc h, BeamcProofs.Ssa.deref_val]; rfl

/-- **`code_row` accepts row `i`** (position `k` of block `b`, not a `Branch`) only when the mirror's
`checkRow` does. `hsmall` is the bound the Rust check guarantees (#1324's `jump_row` /
`entry_body` parameter bound, `Fits.small`). -/
theorem code_row_ok (ar : ArchRel x.a arch) (asc : RowsAscending x)
    (hsmall : x.mf.ops.val.length + 3 ≤ NONE)
    {prog : BeamcCore.Mach.lower_rt.LowProgram} {b k i : Usize}
    (hnb : ∀ blk, x.f.blocks.val[b.val]? = some blk →
      ¬ (k.val = blk.instrs.val.length ∧ isBranch blk.term = true))
    (h : mach_verify.cert.code_row x prog b k i = .ok (.Ok ())) :
    checkRow (absFx x arch) prog.atom_table.val (prog.functions.val.map (·.ssa)) b.val k.val
      i.val = true := by
  unfold mach_verify.cert.code_row at h
  obtain ⟨blk, hblk, h⟩ := bind_ok_iff.mp h
  obtain ⟨hbl, hblk'⟩ := vidx_ok _ _ _ hblk
  have hb : x.f.blocks.val[b.val]? = some blk := by rw [List.getElem?_eq_getElem hbl, hblk']
  obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
  have hro := row_ok (arch := arch) ho
  cases o with
  | none => simp at h
  | some r =>
  simp only at h
  unfold checkRow
  rw [absFx_f, hb, ← hro, Option.map_some]
  dsimp only
  rw [if_neg (hnb blk hb)]
  simp only [lift, bind_ok] at h
  split at h
  · simp at h
  rename_i hna
  split at h
  · simp at h
  rename_i hlt
  split at h
  · simp at h
  rename_i hret
  obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
  have hb1' : b1 = r.loc_across.val.isEmpty := by
    simp only [alloc.vec.Vec.is_empty] at hb1
    rw [← Result.ok_injective hb1]
    cases hl : r.loc_across.val <;> simp [alloc.vec.Vec.length, hl]
  split at h
  swap
  · simp at h
  rename_i hb1t
  obtain ⟨lok, hlok, h⟩ := bind_ok_iff.mp h
  have hlok' := locs_loop_ok (arch := arch) ar _ 0#usize true lok rfl hlok
  split at h
  swap
  · simp at h
  rename_i hlokt
  have hshape : rowShape (absFx x arch) (rowAbs r) = true := by
    have h1 : r.op_at.val ≠ NONE := fun e => hna (UScalar.eq_of_val_eq (by rw [e, none_val]))
    have h2 : r.op_at.val < x.mf.ops.val.length := by
      have := hlt
      simp only [ge_iff_le, not_le] at this
      have hc : (UScalar.cast .Usize r.op_at).val = r.op_at.val := U32.cast_Usize_val_eq _
      simpa [alloc.vec.Vec.len, hc] using this
    have h3 : r.ret_op_at.val = NONE := by
      have e : r.ret_op_at.val = (mach_verify.cert.NONE).val := by simpa using hret
      rw [e, none_val]
    have h4 : r.loc_across.val.isEmpty = true := by rw [← hb1']; exact hb1t
    rw [hlokt] at hlok'
    unfold rowShape
    simp only [rowAbs, absFx_ops, List.isEmpty_map, h4, List.length_map, decide_eq_true_eq,
      Bool.and_true, Bool.true_and, h1, h2, h3, ne_eq, not_false_eq_true, decide_true]
    rw [hlok']
    simp
  rw [hshape, Bool.true_and]
  split at h
  · -- an instruction
    rename_i hk
    have hk' : k.val < blk.instrs.val.length := by simpa [alloc.vec.Vec.len] using hk
    obtain ⟨ins, hins, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, hins'⟩ := vidx_ok _ _ _ hins
    rw [List.getElem?_eq_getElem hk', ← hins']
    simp only
    obtain ⟨dst, hdst, h⟩ := bind_ok_iff.mp h
    have hdst' : dst = rowDst ins := by
      cases ins <;> simp only [mach_verify.cert.const_dst, ok.injEq] at hdst <;> (subst hdst; rfl)
    obtain ⟨i4, hi4, h⟩ := bind_ok_iff.mp h
    have hi4v := add1_ok _ _ hi4
    obtain ⟨o1, ho1, h⟩ := bind_ok_iff.mp h
    have hro1 := row_ok (arch := arch) ho1
    rw [hi4v] at hro1
    cases o1 with
    | none => simp at h
    | some r2 =>
    simp only at h
    rw [← hro1, Option.map_some]
    simp only
    obtain ⟨fl, hfl, h⟩ := bind_ok_iff.mp h
    have hfl' := flow_loop_ok (arch := arch) asc _ 0#usize true fl rfl hfl
    split at h
    swap
    · simp at h
    rename_i hflt
    have hflow : flowInstrOk (absFx x arch) i.val ins (rowAbs r2) = true := by
      rw [hflt] at hfl'
      unfold flowInstrOk
      rw [hfl', ← hdst']
      rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, Bool.true_and]
      simp only [rowAbs]
      all_goals (first | rfl | (cases dst <;> rfl))
    rw [hflow, Bool.true_and]
    cases ins <;> first
      | exact reds_row_ok ar asc hsmall h
      | exact (lit_row_ok ar asc hsmall h).1
      | exact cons_row_ok ar asc hsmall h
      | exact prim_row_ok ar asc h
      | exact silent_row_ok asc h
  · -- the terminator
    rename_i hk
    have hk' : ¬ k.val < blk.instrs.val.length := by simpa [alloc.vec.Vec.len] using hk
    rw [List.getElem?_eq_none (by omega)]
    simp only
    obtain ⟨b2, hb2, h⟩ := bind_ok_iff.mp h
    have hb2' := uses_term_ok_ok (arch := arch) asc hb2
    split at h
    swap
    · simp at h
    rename_i hb2t
    rw [← hb2', hb2t, Bool.true_and]
    cases ht : blk.term with
    | Return vs =>
      rw [ht] at h
      simp only at h
      have := return_row_ok ar asc h
      rwa [BeamcProofs.Ssa.deref_val] at this
    | Raise cls reason =>
      rw [ht] at h
      exact raise_row_ok ar asc h
    | TailCallBif m fu args =>
      rw [ht] at h
      simp only at h
      have := tail_bif_row_ok ar asc h
      rwa [BeamcProofs.Ssa.deref_val] at this
    | TailCallDirect callee args =>
      rw [ht] at h
      simp only at h
      have := tail_direct_row_ok ar asc h
      rwa [BeamcProofs.Ssa.deref_val] at this
    | Jump target args =>
      rw [ht] at h
      simp only [lift, bind_ok] at h
      have hcast : (UScalar.cast .Usize target).val = target.val := U32.cast_Usize_val_eq _
      split at h
      · simp at h
      rename_i htb
      obtain ⟨i5, hi5, h⟩ := bind_ok_iff.mp h
      obtain ⟨hbr, hi5'⟩ := vidx_ok _ _ _ hi5
      obtain ⟨o2, ho2, h⟩ := bind_ok_iff.mp h
      have hro2 := row_ok (arch := arch) ho2
      have hc5 : (UScalar.cast .Usize i5).val = i5.val := U32.cast_Usize_val_eq _
      rw [hc5] at hro2
      cases o2 with
      | none => simp at h
      | some tr =>
      simp only at h
      obtain ⟨fl, hfl, h⟩ := bind_ok_iff.mp h
      split at h
      swap
      · simp at h
      rename_i hflt
      have hj := jump_row_ok ar asc h
      obtain ⟨tblk, tr0, htblk, htr0, hjr⟩ := hj
      rw [hcast] at htblk htr0
      have htr0' : tr0 = i5.val := by
        rw [absFx_blockRow, List.getElem?_map] at htr0
        rw [hcast] at hbr
        rw [List.getElem?_eq_getElem hbr] at htr0
        simp only [Option.map_some, Option.some.injEq] at htr0
        rw [← htr0, hi5']
        simp [hcast]
      have htblk' : x.f.blocks.val[(UScalar.cast .Usize target).val]? = some tblk := by
        rw [hcast]; exact htblk
      have hfl' := edge_loop_ok (arch := arch) asc htblk' _ 0#usize true fl rfl hfl
      rw [hflt] at hfl'
      simp only [absFx_f, htblk, htr0]
      rw [htr0', ← hro2, Option.map_some]
      simp only
      rw [BeamcProofs.Ssa.deref_val, htr0'] at hjr
      rw [hjr, Bool.and_true]
      unfold flowEdgeOk
      rw [hfl', show (0#usize : Usize).val = 0 from rfl, List.drop_zero, Bool.true_and]
      simp only [rowAbs]
      all_goals (first | rfl | simp)
    | Branch _ _ _ _ _ => rw [ht] at h; simp at h
    | Unreachable => rw [ht] at h; simp at h
    | Switch v kind cases d da =>
      rw [ht] at h
      simp only at h
      have := switch_row_ok ar asc h
      rwa [BeamcProofs.Ssa.deref_val, BeamcProofs.Ssa.deref_val] at this
    | TailCallApply _ _ _ => rw [ht] at h; simp at h
    | TailCallFun _ _ => rw [ht] at h; simp at h

/-- **`check_row` accepts row `i`** (position `k` of block `b`) only when the mirror's `checkRow`
does. -/
theorem check_row_ok (ar : ArchRel x.a arch) (asc : RowsAscending x)
    (hsmall : x.mf.ops.val.length + 3 ≤ NONE)
    {prog : BeamcCore.Mach.lower_rt.LowProgram} {b k i : Usize}
    (h : mach_verify.cert.check_row x prog b k i = .ok (.Ok ())) :
    checkRow (absFx x arch) prog.atom_table.val (prog.functions.val.map (·.ssa)) b.val k.val
      i.val = true := by
  unfold mach_verify.cert.check_row at h
  obtain ⟨blk, hblk, h⟩ := bind_ok_iff.mp h
  obtain ⟨hbl, hblk'⟩ := vidx_ok _ _ _ hblk
  have hb : x.f.blocks.val[b.val]? = some blk := by rw [List.getElem?_eq_getElem hbl, hblk']
  obtain ⟨br, hbr, h⟩ := bind_ok_iff.mp h
  have hbr' := at_branch_ok hbr
  split at h
  · rename_i hbt
    obtain ⟨r, hr, hrow⟩ := branch_row_ok (arch := arch) h
    unfold checkRow
    rw [absFx_f, hb, hr]
    dsimp only
    rw [if_pos (hbr'.mp hbt)]
    exact hrow
  · rename_i hbf
    refine code_row_ok ar asc hsmall (fun blk' hblk'' hc => ?_) h
    rw [hb] at hblk''
    cases hblk''
    exact hbf (hbr'.mpr hc)

/-- **`check_block` accepts block `b`** only when the mirror's `checkBlock` does. -/
theorem check_block_mirror (ar : ArchRel x.a arch) (asc : RowsAscending x)
    (hsmall : x.mf.ops.val.length + 3 ≤ NONE)
    {prog : BeamcCore.Mach.lower_rt.LowProgram} {b : Usize}
    (h : mach_verify.cert.check_block x prog b = .ok (.Ok ())) :
    checkBlock (absFx x arch) prog.atom_table.val (prog.functions.val.map (·.ssa)) b.val = true := by
  obtain ⟨blk, hblk, rows⟩ := check_block_ok h
  unfold checkBlock
  rw [absFx_f, hblk]
  simp only [List.all_eq_true, List.mem_range]
  intro k' hk'
  obtain ⟨base, hbase, kk, ii, hkk, hii, hrow⟩ := rows k' (by omega)
  have hbr : (absFx x arch).blockRow[b.val]? = some base.val := by
    rw [absFx_blockRow, List.getElem?_map, hbase]; rfl
  rw [hbr, Option.getD_some, show base.val + k' = ii.val from hii.symm, ← hkk]
  exact check_row_ok ar asc hsmall hrow

end

end BeamcProofs.Sim.F0.CertBridge
