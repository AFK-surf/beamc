import BeamcProofs.CertCheck.SegprodOrigin
import BeamcProofs.CertCheck.SegprodSound
import BeamcProofs.RouteB.E2.Framed
import BeamcProofs.RouteB.E2.EnterInv

/-!
# SegSound: the producer's stack offset along a segment (`EnterInv`'s premises)

`one_op` moves the stack offset `sp` only at `FrameEnter` (`0 → -frame_size`) and `FrameExit`
(`-frame_size → 0`); every other op keeps it (`one_op_sp_keep`). With #1754's paired lemmas
(`one_op_frameEnter_paired`, `one_op_frameExit_paired`) this gives, per producing call, the
producer's half of `RouteB.E2.enterInv_step`'s `frE` / `frX` / `other` (`call_offset`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

set_option hygiene false in
/-- Peel `h : one_op … = ok (r, p', ar', sp', …)` down to its results; at each one, the returned
offset is the input `sp`. -/
macro "sp_auto" : tactic => `(tactic| (
  repeat' (first
    | (have e := Result.ok_injective h
       simp only [Prod.mk.injEq] at e
       exact e.2.2.2.1.symm)
    | (rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h)
    | (split at h)
    | (simp only [uncurry_eq] at h)
    | (simp only at h))))


set_option maxHeartbeats 1000000 in
theorem one_op_sp_Label {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Label x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_MovRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRR x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_MovRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_Load {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Load x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_Store {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Store x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_Lea {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Lea x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_AluRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRR x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_AluRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRI x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_MulOvf {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MulOvf x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_Shift {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Shift x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_CmpRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRR x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_CmpRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_SetCC {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.SetCC x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_Jmp {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jmp x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_Jcc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jcc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  rcases one_op_jcc_split h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, hr⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ | ⟨h1, rfl, rfl⟩
  · rfl
  · rfl
  · rfl

set_option maxHeartbeats 1000000 in
theorem one_op_sp_DivRem {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.DivRem x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 3000000 in
theorem one_op_sp_CallFunc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  rw [bind_eq_ok] at h
  obtain ⟨t1, -, h⟩ := h
  by_cases h1 : x0 = t1
  · rw [if_pos h1] at h
    sp_auto
  · rw [if_neg h1] at h
    rw [bind_eq_ok] at h
    obtain ⟨t2, -, h⟩ := h
    by_cases h2 : x0 = t2
    · rw [if_pos h2] at h
      rw [bind_eq_ok] at h; obtain ⟨i2, -, h⟩ := h
      rw [bind_eq_ok] at h; obtain ⟨o, -, h⟩ := h
      cases o with
      | none => dsimp only at h; sp_auto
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
          sp_auto
        · rw [if_pos rfl] at h
          rw [bind_eq_ok] at h; obtain ⟨i8, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨b1, -, h⟩ := h
          cases b1
          · rw [if_neg Bool.false_ne_true] at h
            sp_auto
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
                sp_auto
              · rw [if_pos rfl] at h
                sp_auto
            · rw [if_pos rfl] at h
              sp_auto
    · rw [if_neg h2] at h
      sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_CallRt_Yield {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .Yield x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_CallRt_GcAlloc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .GcAlloc x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_CallRt_GrowStack {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .GrowStack x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_CallRt_Raise {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .Raise x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_CallRt_ApplyMfa {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .ApplyMfa x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_CallRt_Send {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .Send x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_CallRt_RecvPeek {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .RecvPeek x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_CallRt_RecvWait {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .RecvWait x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_CallRt_RecvRemove {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .RecvRemove x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_CallRt_BifAdd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BifAdd x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_CallRt_BifSub {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BifSub x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_CallRt_BifMul {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BifMul x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_CallRt_BifDiv {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BifDiv x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_CallRt_BifRem {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BifRem x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 3000000 in
theorem one_op_sp_CallRt_BifCmp {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BifCmp x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_CallRt_ApplyFun {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .ApplyFun x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_CallRt_MakeFun {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .MakeFun x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_CallRt_Prim {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .Prim x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_CallRt_BsStartMatch {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BsStartMatch x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_CallRt_BsMatch {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BsMatch x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_TailJmpFunc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpFunc x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_GrowStack {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.GrowStack x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_Ret {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Ret pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_Trap {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Trap pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_LeaSym {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LeaSym x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_PrimDesc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.PrimDesc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 3000000 in
theorem one_op_sp_CallInd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallInd x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_TailJmpInd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpInd x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_LoadIdx {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2} {x3}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LoadIdx x0 x1 x2 x3) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_Bswap {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Bswap x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_RorRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.RorRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_FloatBin {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2} {x3}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatBin x0 x1 x2 x3) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_FloatSqrt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatSqrt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_FloatNeg {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatNeg x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_IntToFloat {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.IntToFloat x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_FloatToInt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatToInt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

set_option maxHeartbeats 1000000 in
theorem one_op_sp_FloatCmp {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatCmp x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  sp_auto

theorem one_op_sp_CallRt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : sp' = sp := by
  cases x0 with
  | Yield => exact one_op_sp_CallRt_Yield h
  | GcAlloc => exact one_op_sp_CallRt_GcAlloc h
  | GrowStack => exact one_op_sp_CallRt_GrowStack h
  | Raise => exact one_op_sp_CallRt_Raise h
  | ApplyMfa => exact one_op_sp_CallRt_ApplyMfa h
  | Send => exact one_op_sp_CallRt_Send h
  | RecvPeek => exact one_op_sp_CallRt_RecvPeek h
  | RecvWait => exact one_op_sp_CallRt_RecvWait h
  | RecvRemove => exact one_op_sp_CallRt_RecvRemove h
  | BifAdd => exact one_op_sp_CallRt_BifAdd h
  | BifSub => exact one_op_sp_CallRt_BifSub h
  | BifMul => exact one_op_sp_CallRt_BifMul h
  | BifDiv => exact one_op_sp_CallRt_BifDiv h
  | BifRem => exact one_op_sp_CallRt_BifRem h
  | BifCmp => exact one_op_sp_CallRt_BifCmp h
  | ApplyFun => exact one_op_sp_CallRt_ApplyFun h
  | MakeFun => exact one_op_sp_CallRt_MakeFun h
  | Prim => exact one_op_sp_CallRt_Prim h
  | BsStartMatch => exact one_op_sp_CallRt_BsStartMatch h
  | BsMatch => exact one_op_sp_CallRt_BsMatch h

/-- **Only the frame ops move the stack offset.** -/
theorem one_op_sp_keep {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {op : beamc_core.mach.MachOp}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar op pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub'))
    (hE : ∀ f, op ≠ .FrameEnter f) (hX : ∀ f, op ≠ .FrameExit f) : sp' = sp := by
  cases op
  · exact one_op_sp_Label h
  · exact one_op_sp_MovRR h
  · exact one_op_sp_MovRI h
  · exact one_op_sp_Load h
  · exact one_op_sp_Store h
  · exact one_op_sp_Lea h
  · exact one_op_sp_AluRR h
  · exact one_op_sp_AluRI h
  · exact one_op_sp_MulOvf h
  · exact one_op_sp_Shift h
  · exact one_op_sp_CmpRR h
  · exact one_op_sp_CmpRI h
  · exact one_op_sp_SetCC h
  · exact one_op_sp_Jmp h
  · exact one_op_sp_Jcc h
  · exact one_op_sp_DivRem h
  · exact one_op_sp_CallFunc h
  · exact one_op_sp_CallRt h
  · exact one_op_sp_TailJmpFunc h
  · exact one_op_sp_GrowStack h
  · exact absurd rfl (hE _)
  · exact absurd rfl (hX _)
  · exact one_op_sp_Ret h
  · exact one_op_sp_Trap h
  · exact one_op_sp_LeaSym h
  · exact one_op_sp_PrimDesc h
  · exact one_op_sp_CallInd h
  · exact one_op_sp_TailJmpInd h
  · exact one_op_sp_LoadIdx h
  · exact one_op_sp_Bswap h
  · exact one_op_sp_RorRI h
  · exact one_op_sp_FloatBin h
  · exact one_op_sp_FloatSqrt h
  · exact one_op_sp_FloatNeg h
  · exact one_op_sp_IntToFloat h
  · exact one_op_sp_FloatToInt h
  · exact one_op_sp_FloatCmp h

/-- `x + y = ok z`: `z` is `x + y`. -/
theorem iadd_val {x y z : I64} (h : x + y = ok z) : z.val = x.val + y.val := by
  have e := IScalar.add_equiv x y
  rw [h] at e
  exact e.2.1

/-- **The producer's half of `enterInv_step`** for one accepted call (`c.r = .Ok o`): `FrameEnter`
leaves `-frame_size` (`frE`); `FrameExit` is at `-frame_size` and adds `frame_size` (`frX`); every
other op keeps the offset (`other`). -/
theorem call_offset {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) {o : mach_verify.segprod.Op}
    (hr : c.r = .Ok o) :
    (∀ f, c.op = .FrameEnter f → c.sp'.val = -(mf.frame_size.val : Int)) ∧
    (∀ f, c.op = .FrameExit f → c.sp.val = -(mf.frame_size.val : Int) ∧
      c.sp.val + mf.frame_size.val = c.sp'.val) ∧
    ((∀ f, c.op ≠ .FrameEnter f) → (∀ f, c.op ≠ .FrameExit f) → c.sp' = c.sp) := by
  have h := c.eq
  rw [hr] at h
  refine ⟨fun f hf => ?_, fun f hf => ?_, fun hE hX => one_op_sp_keep h hE hX⟩
  · rw [hf] at h
    exact (BeamcProofs.RouteB.E2.one_op_frameEnter_paired h).2.2.2
  · rw [hf] at h
    obtain ⟨efr, hsp, -, -, g, -, eg, -, hadd, -⟩ := BeamcProofs.RouteB.E2.one_op_frameExit_paired h
    refine ⟨hsp, ?_⟩
    rw [iadd_val hadd, ← eg, BeamcProofs.RouteB.E2.hcast_u32_i64_val, efr]

/-- **`FrameEnter` leaves a nonzero offset** (`Unent`'s `frE`): only the function's own frame,
which is nonzero (`one_op_frameEnter_paired`). -/
theorem call_frameEnter_ne {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) {o : mach_verify.segprod.Op}
    (hr : c.r = .Ok o) {f : U32} (hf : c.op = .FrameEnter f) : c.sp'.val ≠ 0 := by
  have h := c.eq
  rw [hr, hf] at h
  obtain ⟨efr, hne, -, hv⟩ := BeamcProofs.RouteB.E2.one_op_frameEnter_paired h
  rw [hv]
  intro h0
  apply hne
  rw [efr]
  apply UScalar.eq_of_val_eq
  first
    | (simp only [UScalar.ofNatCore_val_eq]; omega)
    | scalar_tac

end BeamcProofs.CertCheck.SegprodTrace
