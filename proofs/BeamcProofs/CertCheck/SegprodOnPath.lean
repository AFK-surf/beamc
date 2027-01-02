import BeamcProofs.CertCheck.SegprodGoto
import BeamcProofs.CertCheck.SegprodGcStub

/-!
# The labels a walk has gone over (`on_path`; BRANCH-HOP, LV)

`one_op` adds to `on_path` at a `Label` it absorbs (`Goto`) and nowhere else (`one_op_onPath`). It absorbs a cut
`Label` only at the walk's `start`, and no label twice (`label_goto`). So an absorbed run stops where it arrives at
a cut `Label` (`Absorb.goto`'s `nc`): only the walk's first op can be one (`Seen`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.SubstMemo (vec_push_ok)
open BeamcProofs.CertCheck.SegprodGcStub (has_u32_false)

set_option hygiene false in
/-- Peel a `one_op` arm that hands `on_path` back. -/
macro "onp_auto" : tactic => `(tactic| (
  repeat' (first
    | (have e := Result.ok_injective h
       simp only [Prod.mk.injEq] at e
       exact e.2.2.2.2.1.symm)
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h⟩ := h
       try simp only [uncurry_eq] at h)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

set_option maxHeartbeats 1000000 in
theorem one_op_onp_MovRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRR x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_MovRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_Load {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Load x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_Store {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Store x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_Lea {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Lea x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_AluRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRR x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_AluRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRI x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_MulOvf {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MulOvf x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_Shift {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Shift x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_CmpRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRR x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_CmpRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_SetCC {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.SetCC x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_Jmp {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jmp x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_Jcc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jcc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  rcases one_op_jcc_split h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, hr⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ | ⟨h1, rfl, rfl⟩
  · rfl
  · rfl
  · rfl

set_option maxHeartbeats 1000000 in
theorem one_op_onp_DivRem {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.DivRem x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 3000000 in
theorem one_op_onp_CallFunc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  rw [bind_eq_ok] at h
  obtain ⟨t1, -, h⟩ := h
  by_cases h1 : x0 = t1
  · rw [if_pos h1] at h
    onp_auto
  · rw [if_neg h1] at h
    rw [bind_eq_ok] at h
    obtain ⟨t2, -, h⟩ := h
    by_cases h2 : x0 = t2
    · rw [if_pos h2] at h
      rw [bind_eq_ok] at h; obtain ⟨i2, -, h⟩ := h
      rw [bind_eq_ok] at h; obtain ⟨o, -, h⟩ := h
      cases o with
      | none => dsimp only at h; onp_auto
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
          onp_auto
        · rw [if_pos rfl] at h
          rw [bind_eq_ok] at h; obtain ⟨i8, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨b1, -, h⟩ := h
          cases b1
          · rw [if_neg Bool.false_ne_true] at h
            onp_auto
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
                onp_auto
              · rw [if_pos rfl] at h
                onp_auto
            · rw [if_pos rfl] at h
              onp_auto
    · rw [if_neg h2] at h
      onp_auto

set_option maxHeartbeats 3000000 in
theorem one_op_onp_CallRt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_TailJmpFunc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpFunc x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_GrowStack {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.GrowStack x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_FrameEnter {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameEnter x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_FrameExit {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameExit x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_Ret {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Ret pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_Trap {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Trap pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_LeaSym {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LeaSym x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_PrimDesc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.PrimDesc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_CallInd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallInd x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_TailJmpInd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpInd x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_LoadIdx {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2} {x3}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LoadIdx x0 x1 x2 x3) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_Bswap {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Bswap x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_RorRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.RorRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_FloatBin {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2} {x3}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatBin x0 x1 x2 x3) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_FloatSqrt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatSqrt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_FloatNeg {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatNeg x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_IntToFloat {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.IntToFloat x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_FloatToInt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatToInt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_onp_FloatCmp {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatCmp x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    onPath' = onPath := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  onp_auto

variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}

/-- **Every op but a `Label` hands `on_path` back.** -/
theorem one_op_onPath (c : Call mf sigs atoms) (hn : ∀ l, c.op ≠ .Label l) : c.onPath' = c.onPath := by
  have h := c.eq
  generalize hop : c.op = op at h
  cases op
  · exact absurd hop (hn _)
  · exact one_op_onp_MovRR h
  · exact one_op_onp_MovRI h
  · exact one_op_onp_Load h
  · exact one_op_onp_Store h
  · exact one_op_onp_Lea h
  · exact one_op_onp_AluRR h
  · exact one_op_onp_AluRI h
  · exact one_op_onp_MulOvf h
  · exact one_op_onp_Shift h
  · exact one_op_onp_CmpRR h
  · exact one_op_onp_CmpRI h
  · exact one_op_onp_SetCC h
  · exact one_op_onp_Jmp h
  · exact one_op_onp_Jcc h
  · exact one_op_onp_DivRem h
  · exact one_op_onp_CallFunc h
  · exact one_op_onp_CallRt h
  · exact one_op_onp_TailJmpFunc h
  · exact one_op_onp_GrowStack h
  · exact one_op_onp_FrameEnter h
  · exact one_op_onp_FrameExit h
  · exact one_op_onp_Ret h
  · exact one_op_onp_Trap h
  · exact one_op_onp_LeaSym h
  · exact one_op_onp_PrimDesc h
  · exact one_op_onp_CallInd h
  · exact one_op_onp_TailJmpInd h
  · exact one_op_onp_LoadIdx h
  · exact one_op_onp_Bswap h
  · exact one_op_onp_RorRI h
  · exact one_op_onp_FloatBin h
  · exact one_op_onp_FloatSqrt h
  · exact one_op_onp_FloatNeg h
  · exact one_op_onp_IntToFloat h
  · exact one_op_onp_FloatToInt h
  · exact one_op_onp_FloatCmp h

/-- **A `Label` the walk goes over**: no cut unless it is the walk's `start`, and a new one on the path. -/
theorem label_goto (c : Call mf sigs atoms) {q : Usize} (hr : c.r = .Ok (.Goto q)) {l : U32}
    (hop : c.op = .Label l) :
    (c.pos ≠ c.start → mach_verify.segprod.cut_of c.pB l = ok opt_verify.seg.NONE) ∧
      l ∉ c.onPath.val ∧ c.onPath'.val = c.onPath.val ++ [l] := by
  have h := c.eq
  rw [hr, hop] at h
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  obtain ⟨cc, hcc, h⟩ := (bind_eq_ok _ _ _).mp h
  have tail : ∀ {on1 : alloc.vec.Vec U32},
      mach_verify.segprod.has_u32 (alloc.vec.Vec.deref c.onPath) l = ok false →
      alloc.vec.Vec.push c.onPath l = ok on1 → on1 = c.onPath' →
      l ∉ c.onPath.val ∧ c.onPath'.val = c.onPath.val ++ [l] := by
    intro on1 h1 h2 h3
    have h4 := has_u32_false h1
    refine ⟨by simpa using h4, ?_⟩
    rw [← h3, vec_push_ok h2]
  split at h
  · rename_i hps
    split at h
    · exfalso
      obtain ⟨⟨r1, p1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      simp only [uncurry_eq] at h
      obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
      cases cf with
      | Continue v =>
        simp only at h
        obtain ⟨⟨p2, f1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
        simp only [uncurry_eq] at h
        have e := Result.ok_injective h
        simp at e
      | Break rs =>
        simp only at h
        obtain ⟨r2, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        exact from_residual_ne hr2 _ e.1
    · rename_i hcn
      have hcn : cc = opt_verify.seg.NONE := UScalar.eq_of_val_eq (by simpa using hcn)
      subst hcn
      refine ⟨fun _ => hcc, ?_⟩
      obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
      cases b with
      | true => simp at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨on1, hon, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        exact tail hb hon e.2.2.2.2.1
  · rename_i hps
    have hps : c.pos = c.start := UScalar.eq_of_val_eq (by simpa using hps)
    refine ⟨fun hne => absurd hps hne, ?_⟩
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b with
    | true => simp at h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨on1, hon, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      exact tail hb hon e.2.2.2.2.1

/-- **`l` is a cut label** of the producer `p`. -/
def IsCut (p : mach_verify.segprod.Prod) (l : U32) : Prop :=
  ∃ cc, mach_verify.segprod.cut_of p l = ok cc ∧ cc ≠ opt_verify.seg.NONE

theorem IsCut.congr {p p' : mach_verify.segprod.Prod} (h : p'.cut_of = p.cut_of) {l : U32}
    (i : IsCut p l) : IsCut p' l := by
  obtain ⟨cc, h1, h2⟩ := i
  refine ⟨cc, ?_, h2⟩
  unfold mach_verify.segprod.cut_of at h1 ⊢
  rw [h]
  exact h1

variable (mf) in
/-- **The walk's `start` label is on its path**, or the walk is still where the task began (`tp`), with no step. -/
def Seen (start : Usize) (tp : Nat × I64) (onPath : alloc.vec.Vec U32) (pos : Usize) (sp : I64) (prev : U32) : Prop :=
  (∀ l, mf.ops.val[start.val]? = some (.Label l) → l ∈ onPath.val) ∨
    ((pos.val, sp) = tp ∧ prev = opt_verify.seg.NONE)

/-- **A call the walk goes over** is at the task's beginning, or at no cut `Label`. -/
theorem Seen.noCut {c : Call mf sigs atoms} {tp : Nat × I64} {q : Usize}
    (s : Seen mf c.start tp c.onPath c.pos c.sp c.prev) (hr : c.r = .Ok (.Goto q)) :
    ((c.pos.val, c.sp) = tp ∧ c.prev = opt_verify.seg.NONE) ∨ ∀ l, c.op = .Label l → ¬ IsCut c.pB l := by
  rcases s with s | s
  · right
    rintro l hop ⟨cc, h1, h2⟩
    obtain ⟨g1, g2, -⟩ := label_goto c hr hop
    by_cases hps : c.pos = c.start
    · exact g2 (s l (by rw [← hps, c.atOp, hop]))
    · rw [g1 hps] at h1
      exact h2 (Result.ok_injective h1).symm
  · exact .inl s

/-- **After a call the walk goes on from**, its `start` label is on the path, when the task began at `start` or
`start` is no op. -/
theorem Seen.next {c : Call mf sigs atoms} {tp : Nat × I64}
    (hs : tp.1 = c.start.val ∨ mf.ops.val[c.start.val]? = none)
    (s : Seen mf c.start tp c.onPath c.pos c.sp c.prev)
    (hr : ∀ l, c.op = .Label l → ∃ q, c.r = .Ok (.Goto q)) :
    ∀ l, mf.ops.val[c.start.val]? = some (.Label l) → l ∈ c.onPath'.val := by
  intro l hl
  by_cases hn : ∃ l', c.op = .Label l'
  · obtain ⟨l', hop⟩ := hn
    obtain ⟨q, hq⟩ := hr l' hop
    obtain ⟨-, -, g3⟩ := label_goto c hq hop
    rw [g3]
    rcases s with s | ⟨s, -⟩
    · exact List.mem_append_left _ (s l hl)
    · rcases hs with hs | hs
      · have hp : c.pos.val = c.start.val := (congrArg Prod.fst s).trans hs
        have := c.atOp
        rw [hp, hl, hop] at this
        cases this
        simp
      · rw [hs] at hl
        cases hl
  · have hn' : ∀ l', c.op ≠ .Label l' := fun l' h => hn ⟨l', h⟩
    rw [one_op_onPath c hn']
    rcases s with s | ⟨s, -⟩
    · exact s l hl
    · rcases hs with hs | hs
      · have hp : c.pos.val = c.start.val := (congrArg Prod.fst s).trans hs
        have := c.atOp
        rw [hp, hl] at this
        exact absurd (Option.some.inj this).symm (hn' l)
      · rw [hs] at hl
        cases hl

end BeamcProofs.CertCheck.SegprodTrace
