import BeamcProofs.CertCheck.SegprodLink

/-!
# The ops the producer goes over without a step (MACRO-FACTS; LV)

`one_op` returns `Goto` at five ops only: a `Label`, a `Jmp`, a `Jcc` (the folded check, or a cold
stub) and a resolver's `CmpRI` and `CallInd` (`goto_op`). Every other op gives a step, ends the walk of its
path, or is refused. Peeled like `SegprodLink.one_op_lk`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.SubstMemo (vec_push_ok vec_index_mut_ok)

set_option hygiene false in
/-- Peel a `one_op` arm whose leaves are no `Goto`. -/
macro "ng_auto" : tactic => `(tactic| (
  repeat' (first
    | (have e := Result.ok_injective h
       simp only [Prod.mk.injEq] at e
       obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
       intro q hq
       first
         | (cases hq; done)
         | exact absurd hq (from_residual_ne ‹_› _)
         | exact absurd hq ((float_un_so ‹_›).1 q)
         | exact absurd hq ((call_bif_direct_so ‹_›).1 q)
         | exact absurd hq ((rt_row_call_so ‹_›).1 q)
         | exact absurd hq ((apply_mfa_tail_so ‹_›).1 q)
         | exact absurd hq ((apply_mfa_call_so ‹_›).1 q))
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h⟩ := h
       try simp only [uncurry_eq] at h)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

set_option maxHeartbeats 1000000 in
theorem one_op_ng_MovRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRR x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_MovRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_Load {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Load x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_Store {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Store x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_Lea {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Lea x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_AluRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRR x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_AluRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRI x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_MulOvf {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MulOvf x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_Shift {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Shift x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_CmpRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRR x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
/-- The resolver's own `CmpRI cret, 0` gives no step and goes on at the next op; any other `CmpRI` gives a step. -/
theorem one_op_goto_CmpRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r = .Ok (.Goto q) → q.val = pos.val + 1 := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  repeat' (first
    | (have e := Result.ok_injective h
       simp only [Prod.mk.injEq] at e
       obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
       intro q hq
       first
         | (cases hq; done)
         | (cases hq; exact BeamcProofs.Ssa.add1_ok _ _ (by assumption)))
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h⟩ := h
       try simp only [uncurry_eq] at h)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))

set_option maxHeartbeats 1000000 in
theorem one_op_ng_SetCC {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.SetCC x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_DivRem {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.DivRem x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
/-- **`packed_export_call`** never returns `Goto`. -/
theorem packed_export_call_ng {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {atoms : Slice String} {m f n : U32}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.packed_export_call p mf ar pos s atoms m f n = ok (r, p', ar')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.packed_export_call at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hm : i ≥ atoms.len
  · rw [if_pos hm] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    intro q hq; rw [← e.1] at hq; cases hq
  rw [if_neg hm] at h
  obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hf : i2 ≥ atoms.len
  · rw [if_pos hf] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    intro q hq; rw [← e.1] at hq; cases hq
  rw [if_neg hf] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ba, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases ha : ba = true
  · rw [if_pos ha] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    intro q hq; rw [← e.1] at hq; cases hq
  rw [if_neg ha] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o_arg, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases harg : core.option.Option.is_some o_arg = true
  · rw [if_pos harg] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    intro q hq; rw [← e.1] at hq; cases hq
  rw [if_neg harg] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hb : b = true
  swap
  · rw [if_neg hb] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    intro q hq; rw [← e.1] at hq; cases hq
  rw [if_pos hb] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases cf with
  | Continue val =>
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    intro q hq; rw [← e.1] at hq; cases hq
  | Break res =>
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    intro q hq; rw [← e.1] at hq
    exact absurd hq (from_residual_ne hr1 _)

set_option maxHeartbeats 3000000 in
theorem one_op_ng_CallFunc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  rw [bind_eq_ok] at h
  obtain ⟨t1, -, h⟩ := h
  by_cases h1 : x0 = t1
  · rw [if_pos h1] at h
    ng_auto
  · rw [if_neg h1] at h
    rw [bind_eq_ok] at h
    obtain ⟨t2, -, h⟩ := h
    by_cases h2 : x0 = t2
    · rw [if_pos h2] at h
      rw [bind_eq_ok] at h; obtain ⟨i2, -, h⟩ := h
      rw [bind_eq_ok] at h; obtain ⟨o, -, h⟩ := h
      cases o with
      | none => dsimp only at h; ng_auto
      | some k =>
        dsimp only at h
        rw [bind_eq_ok] at h; obtain ⟨i3, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨m, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨i4, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨i5, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨f, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨i6, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨i7, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨n, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨b, -, h⟩ := h
        cases b
        · rw [if_neg Bool.false_ne_true] at h
          ng_auto
          cases Result.ok_injective h
          exact packed_export_call_ng hx
        · rw [if_pos rfl] at h
          rw [bind_eq_ok] at h; obtain ⟨i8, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨b1, -, h⟩ := h
          cases b1
          · rw [if_neg Bool.false_ne_true] at h
            ng_auto
          · rw [if_pos rfl] at h
            rw [bind_eq_ok] at h; obtain ⟨i9, -, h⟩ := h
            rw [bind_eq_ok] at h; obtain ⟨r0, -, h⟩ := h
            rw [bind_eq_ok] at h; obtain ⟨s, -, h⟩ := h
            rw [bind_eq_ok] at h; obtain ⟨⟨ws, ar1⟩, -, h⟩ := h
            try simp only [uncurry_eq] at h
            rw [bind_eq_ok] at h; obtain ⟨⟨roots, ar2⟩, -, h⟩ := h
            try simp only [uncurry_eq] at h
            rw [bind_eq_ok] at h; obtain ⟨b2, -, h⟩ := h
            cases b2
            · rw [if_neg Bool.false_ne_true] at h
              rw [bind_eq_ok] at h; obtain ⟨b3, -, h⟩ := h
              cases b3
              · rw [if_neg Bool.false_ne_true] at h
                ng_auto
              · rw [if_pos rfl] at h
                ng_auto
            · rw [if_pos rfl] at h
              ng_auto
    · rw [if_neg h2] at h
      ng_auto

private theorem bs_call_body_ng {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {op : U32} {collects : Bool}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (hx : (do
      let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 1#usize
      let (ms, ar1) ← mach_verify.segprod.reg p ar i s
      if collects then do
        let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 2#usize
        let o ← mach_verify.segprod.const_before mf pos i1
        match o with
        | none => ok (core.result.Result.Err mach_verify.segprod.ERR_CALLRT, ar1)
        | some c => do
          let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 4#usize
          let o1 ← mach_verify.segprod.const_before mf pos i2
          match o1 with
          | none => ok (core.result.Result.Err mach_verify.segprod.ERR_CALLRT, ar1)
          | some f => do
            let imm ← alloc.vec.Vec.push (alloc.vec.Vec.new U64) c
            let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 3#usize
            let o2 ← mach_verify.segprod.const_before mf pos i3
            let (ar2, imm1, args) ←
              match o2 with
              | none => do
                let (i4, ar3) ← mach_verify.segprod.reg p ar1 i3 s
                let args1 ← alloc.vec.Vec.push (alloc.vec.Vec.new U32) i4
                ok (ar3, imm, args1)
              | some bits => do
                let imm2 ← alloc.vec.Vec.push imm bits
                ok (ar1, imm2, alloc.vec.Vec.new U32)
            let imm2 ← alloc.vec.Vec.push imm1 f
            let args1 ← alloc.vec.Vec.push args ms
            let cret ← lift (UScalar.cast .U32 p.ri.cret)
            let s1 ← lift (Array.to_slice (Array.make 1#usize [cret]))
            let (ws1, ar3) ← mach_verify.segprod.call_clobbers p ar2 s1
            if collects then do
              let (roots, ar4) ← mach_verify.segprod.call_roots p mf ar3 pos s
              ok (core.result.Result.Ok (mach_verify.segprod.Op.Step
                (opt_verify.seg.StepKind.Barrier op imm2 args1 roots) ws1), ar4)
            else
              ok (core.result.Result.Ok (mach_verify.segprod.Op.Step
                (opt_verify.seg.StepKind.Barrier op imm2 args1
                  (alloc.vec.Vec.new opt_verify.seg.Loc)) ws1), ar3)
      else do
        let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 2#usize
        let (i2, ar2) ← mach_verify.segprod.reg p ar1 i1 s
        let args ← alloc.vec.Vec.push (alloc.vec.Vec.new U32) i2
        let args1 ← alloc.vec.Vec.push args ms
        let cret ← lift (UScalar.cast .U32 p.ri.cret)
        let s1 ← lift (Array.to_slice (Array.make 1#usize [cret]))
        let (ws1, ar3) ← mach_verify.segprod.call_clobbers p ar2 s1
        if collects then do
          let (roots, ar4) ← mach_verify.segprod.call_roots p mf ar3 pos s
          ok (core.result.Result.Ok (mach_verify.segprod.Op.Step
            (opt_verify.seg.StepKind.Barrier op (alloc.vec.Vec.new U64) args1 roots) ws1), ar4)
        else
          ok (core.result.Result.Ok (mach_verify.segprod.Op.Step
            (opt_verify.seg.StepKind.Barrier op (alloc.vec.Vec.new U64) args1
              (alloc.vec.Vec.new opt_verify.seg.Loc)) ws1), ar3)) = ok (r, ar')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  intro q hr
  obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  obtain ⟨⟨_, _⟩, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  cases collects
  · simp only [Bool.false_eq_true, ↓reduceIte] at hx
    obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    obtain ⟨⟨_, _⟩, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    obtain ⟨⟨_, _⟩, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    have e := Result.ok_injective hx; simp only [Prod.mk.injEq] at e
    cases (e.1.trans hr)
  · simp only [↓reduceIte] at hx
    obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    obtain ⟨o, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    cases o with
    | none =>
      have e := Result.ok_injective hx; simp only [Prod.mk.injEq] at e; cases (e.1.trans hr)
    | some c =>
      obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨o1, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
      cases o1 with
      | none =>
        have e := Result.ok_injective hx; simp only [Prod.mk.injEq] at e; cases (e.1.trans hr)
      | some f =>
        obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨⟨_, _, _⟩, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨⟨_, _⟩, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨⟨_, _⟩, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have e := Result.ok_injective hx; simp only [Prod.mk.injEq] at e
        cases (e.1.trans hr)

private theorem bs_call_ng {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {op : U32} {collects : Bool}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (hx : mach_verify.segprod.bs_call p mf ar pos s op collects = ok (r, ar')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.bs_call at hx
  split at hx
  · split at hx
    · intro q hr
      have e := Result.ok_injective hx
      simp only [Prod.mk.injEq] at e
      have er := e.1.trans hr
      cases er
    · exact bs_call_body_ng hx
  · exact bs_call_body_ng hx

set_option maxHeartbeats 3000000 in
theorem one_op_ng_CallRt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  cases x0 with
  | BsStartMatch | BsMatch =>
    unfold mach_verify.segprod.one_op at h
    obtain ⟨⟨r1, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact bs_call_ng h1
  | _ =>
    unfold mach_verify.segprod.one_op at h
    simp only at h
    ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_TailJmpFunc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpFunc x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_GrowStack {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.GrowStack x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_FrameEnter {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameEnter x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_FrameExit {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameExit x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_Ret {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} 
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Ret pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_Trap {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} 
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Trap pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_LeaSym {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LeaSym x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_PrimDesc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.PrimDesc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_TailJmpInd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpInd x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_LoadIdx {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2} {x3}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LoadIdx x0 x1 x2 x3) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_Bswap {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Bswap x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_RorRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.RorRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_FloatBin {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2} {x3}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatBin x0 x1 x2 x3) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_FloatSqrt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatSqrt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_FloatNeg {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatNeg x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_IntToFloat {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.IntToFloat x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_FloatToInt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatToInt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ng_FloatCmp {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatCmp x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    ∀ q, r ≠ .Ok (.Goto q) := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ng_auto

/-- **`one_op` goes on without a step at four ops only.** -/
theorem goto_op {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) {q : Usize} (hr : c.r = .Ok (.Goto q)) :
    (∃ l, c.op = .Label l) ∨ (∃ l, c.op = .Jmp l) ∨ (∃ cond l, c.op = .Jcc cond l) ∨
      (∃ reg sp, c.op = .CallInd reg sp) ∨ ∃ reg imm, c.op = .CmpRI reg imm := by
  have h := c.eq
  rw [hr] at h
  generalize hop : c.op = op at h
  cases op
  · exact .inl ⟨_, rfl⟩
  · exact absurd rfl (one_op_ng_MovRR h q)
  · exact absurd rfl (one_op_ng_MovRI h q)
  · exact absurd rfl (one_op_ng_Load h q)
  · exact absurd rfl (one_op_ng_Store h q)
  · exact absurd rfl (one_op_ng_Lea h q)
  · exact absurd rfl (one_op_ng_AluRR h q)
  · exact absurd rfl (one_op_ng_AluRI h q)
  · exact absurd rfl (one_op_ng_MulOvf h q)
  · exact absurd rfl (one_op_ng_Shift h q)
  · exact absurd rfl (one_op_ng_CmpRR h q)
  · exact .inr (.inr (.inr (.inr ⟨_, _, rfl⟩)))
  · exact absurd rfl (one_op_ng_SetCC h q)
  · exact .inr (.inl ⟨_, rfl⟩)
  · exact .inr (.inr (.inl ⟨_, _, rfl⟩))
  · exact absurd rfl (one_op_ng_DivRem h q)
  · exact absurd rfl (one_op_ng_CallFunc h q)
  · exact absurd rfl (one_op_ng_CallRt h q)
  · exact absurd rfl (one_op_ng_TailJmpFunc h q)
  · exact absurd rfl (one_op_ng_GrowStack h q)
  · exact absurd rfl (one_op_ng_FrameEnter h q)
  · exact absurd rfl (one_op_ng_FrameExit h q)
  · exact absurd rfl (one_op_ng_Ret h q)
  · exact absurd rfl (one_op_ng_Trap h q)
  · exact absurd rfl (one_op_ng_LeaSym h q)
  · exact absurd rfl (one_op_ng_PrimDesc h q)
  · exact .inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))
  · exact absurd rfl (one_op_ng_TailJmpInd h q)
  · exact absurd rfl (one_op_ng_LoadIdx h q)
  · exact absurd rfl (one_op_ng_Bswap h q)
  · exact absurd rfl (one_op_ng_RorRI h q)
  · exact absurd rfl (one_op_ng_FloatBin h q)
  · exact absurd rfl (one_op_ng_FloatSqrt h q)
  · exact absurd rfl (one_op_ng_FloatNeg h q)
  · exact absurd rfl (one_op_ng_IntToFloat h q)
  · exact absurd rfl (one_op_ng_FloatToInt h q)
  · exact absurd rfl (one_op_ng_FloatCmp h q)

/-- **A resolver's `CmpRI` goes on at the next op.** -/
theorem cmpRI_goto {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) {q : Usize} (hr : c.r = .Ok (.Goto q))
    {reg : U8} {imm : I32} (hop : c.op = .CmpRI reg imm) : q.val = c.pos.val + 1 := by
  have h := c.eq
  rw [hop] at h
  exact one_op_goto_CmpRI h q hr

/-- **A resolver's `CallInd` goes on at the next op.** -/
theorem callInd_goto {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) {q : Usize} (hr : c.r = .Ok (.Goto q))
    {reg : U8} {n : U32} (hop : c.op = .CallInd reg n) : q.val = c.pos.val + 1 := by
  have h := c.eq
  rw [hr, hop] at h
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  obtain ⟨⟨r1, p1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, -⟩ := e
  unfold mach_verify.segprod.call_ind at h1
  repeat' (first
    | (rw [bind_eq_ok] at h1; obtain ⟨_, _, h1⟩ := h1)
    | (split at h1))
  all_goals (
    have e := Result.ok_injective h1
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Goto.injEq,
      reduceCtorEq, false_and] at e)
  obtain ⟨rfl, -⟩ := e
  have := UScalar.add_equiv c.pos 1#usize
  rw [‹c.pos + 1#usize = ok _›] at this
  simp at this
  omega

end BeamcProofs.CertCheck.SegprodTrace
