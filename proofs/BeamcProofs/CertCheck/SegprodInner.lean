import BeamcProofs.CertCheck.JccSteps
import BeamcProofs.CertCheck.SegprodEvent

/-!
# The steps a call pushes itself (EMPTY-STEPS; LV)

Only a runtime call with a collection, a `Jcc` and the packed resolver's tail call push a step of their own that is not
an `End` (`one_op_ie`): `one_op` hands a step back for the walk to push, or ends the segment. A `CallFunc` that does not
end the walk pushes nothing (`one_op_len_CallFunc`). So a call with two steps, the first no `End`, is one of those:
`EmptySel.inner_next`, which tells whether a walk inside a call is past the call's empty step.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

/-- The end of a segment. -/
def IsEnd : StepKind → Prop
  | .End => True
  | _ => False

theorem isEnd_skel {k : StepKind} (h : IsEnd (skel k)) : k = .End := by
  cases k <;> simp_all [skel, IsEnd]

theorem push_end_ie {p p' : mach_verify.segprod.Prod} {e : opt_verify.seg.SegEnd}
    {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.push_end p e = ok (r, p')) : New IsEnd p p' := by
  rcases push_end_ok h with ⟨-, rfl⟩ | ⟨i, -, -, hs, -, -⟩
  · exact .refl _
  · exact .of_append (push_end_ext h) hs rfl trivial

theorem push_edge_ie {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {block : U32} {s : I64} {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.push_edge p mf block s = ok (r, p')) : New IsEnd p p' := by
  unfold mach_verify.segprod.push_edge at h
  obtain ⟨i, -, h1⟩ := (bind_eq_ok _ _ _).mp h
  split at h1
  · cases Result.ok_injective h1
    exact .refl _
  · exact push_end_ie h1

/-! ## `ie_auto`: `ne_auto` for `IsEnd` -/

set_option hygiene false in
macro "ie_step" : tactic => `(tactic| (
  first
    | refine (push_end_ie hx).trans ?_
    | refine (push_edge_ie hx).trans ?_
    | refine (link_new hx).trans ?_
    | refine (excb_new hx).trans ?_
    | refine (call_ind_new hx).trans ?_
    | refine (rt_row_call_new hx).trans ?_
    | skip))

set_option hygiene false in
macro "ie_peel" : tactic => `(tactic| (
  rw [bind_eq_ok] at h
  obtain ⟨x, hx, h2⟩ := h
  try simp only [uncurry_eq] at h2
  (try (split at hx <;> (have ehx := Result.ok_injective hx; subst ehx))) <;>
    (ie_step
     have h := h2
     clear h2)))

set_option hygiene false in
macro "ie_auto" : tactic => `(tactic| (
  repeat' (first
    | new_leaf
    | ie_peel
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

/-! ## `one_op`, by op -/

section Ops
variable {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
  {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
  {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
  {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
  {r : core.result.Result mach_verify.segprod.Op U16}

set_option maxHeartbeats 1000000 in
theorem one_op_ie_Label {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Label x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_MovRR {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRR x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_MovRI {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_Load {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Load x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_Store {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Store x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_Lea {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Lea x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_AluRR {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRR x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_AluRI {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRI x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_MulOvf {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MulOvf x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_Shift {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Shift x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_CmpRR {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRR x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_CmpRI {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_SetCC {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.SetCC x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_Jmp {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jmp x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_DivRem {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.DivRem x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_TailJmpFunc {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpFunc x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_FrameEnter {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameEnter x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_FrameExit {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameExit x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_Ret
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Ret pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_Trap
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Trap pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_LeaSym {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LeaSym x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_PrimDesc {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.PrimDesc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_CallInd {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallInd x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_TailJmpInd {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpInd x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_LoadIdx {x0} {x1} {x2} {x3}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LoadIdx x0 x1 x2 x3) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_Bswap {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Bswap x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_RorRI {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.RorRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_FloatBin {x0} {x1} {x2} {x3}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatBin x0 x1 x2 x3) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_FloatSqrt {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatSqrt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_FloatNeg {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatNeg x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_IntToFloat {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.IntToFloat x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_FloatToInt {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatToInt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ie_FloatCmp {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatCmp x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ie_auto

set_option maxHeartbeats 2000000 in
/-- A `CallRt` other than a collection's and a tail resolver's. -/
theorem one_op_ie_CallRt {sym : beamc_core.mach.RtSym} {k} (hy : sym ≠ .Yield) (hg : sym ≠ .GcAlloc)
    (hm : sym ≠ .ApplyMfa) (hf : sym ≠ .ApplyFun)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt sym k) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  unfold mach_verify.segprod.one_op at h
  cases sym with
  | Yield => exact absurd rfl hy
  | GcAlloc => exact absurd rfl hg
  | ApplyMfa => exact absurd rfl hm
  | ApplyFun => exact absurd rfl hf
  | _ =>
    try simp only at h
    ie_auto

/-- **The ops a call pushes a step at, other than an `End`.** -/
def PairOp (op : beamc_core.mach.MachOp) : Prop :=
  (∃ f n, op = .CallFunc f n) ∨ (∃ n, op = .GrowStack n) ∨ (∃ n, op = .CallRt .Yield n) ∨
    (∃ n, op = .CallRt .GcAlloc n) ∨ (∃ n, op = .CallRt .ApplyMfa n) ∨ (∃ n, op = .CallRt .ApplyFun n) ∨
    ∃ cond l, op = .Jcc cond l

/-- **At any other op a call pushes `End`s only.** -/
theorem one_op_ie {op : beamc_core.mach.MachOp} (no : ¬ PairOp op)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar op pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New IsEnd p p' := by
  cases op
  · exact one_op_ie_Label h
  · exact one_op_ie_MovRR h
  · exact one_op_ie_MovRI h
  · exact one_op_ie_Load h
  · exact one_op_ie_Store h
  · exact one_op_ie_Lea h
  · exact one_op_ie_AluRR h
  · exact one_op_ie_AluRI h
  · exact one_op_ie_MulOvf h
  · exact one_op_ie_Shift h
  · exact one_op_ie_CmpRR h
  · exact one_op_ie_CmpRI h
  · exact one_op_ie_SetCC h
  · exact one_op_ie_Jmp h
  · exact (no (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, rfl⟩))))))).elim
  · exact one_op_ie_DivRem h
  · exact (no (.inl ⟨_, _, rfl⟩)).elim
  · exact one_op_ie_CallRt (fun e => no (.inr (.inr (.inl ⟨_, by rw [e]⟩))))
      (fun e => no (.inr (.inr (.inr (.inl ⟨_, by rw [e]⟩)))))
      (fun e => no (.inr (.inr (.inr (.inr (.inl ⟨_, by rw [e]⟩))))))
      (fun e => no (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, by rw [e]⟩))))))) h
  · exact one_op_ie_TailJmpFunc h
  · exact (no (.inr (.inl ⟨_, rfl⟩))).elim
  · exact one_op_ie_FrameEnter h
  · exact one_op_ie_FrameExit h
  · exact one_op_ie_Ret h
  · exact one_op_ie_Trap h
  · exact one_op_ie_LeaSym h
  · exact one_op_ie_PrimDesc h
  · exact one_op_ie_CallInd h
  · exact one_op_ie_TailJmpInd h
  · exact one_op_ie_LoadIdx h
  · exact one_op_ie_Bswap h
  · exact one_op_ie_RorRI h
  · exact one_op_ie_FloatBin h
  · exact one_op_ie_FloatSqrt h
  · exact one_op_ie_FloatNeg h
  · exact one_op_ie_IntToFloat h
  · exact one_op_ie_FloatToInt h
  · exact one_op_ie_FloatCmp h

/-! ## A `CallFunc` that goes on -/

/-- Unless it ends the walk, the call pushes nothing. -/
abbrev SameSteps (r : core.result.Result mach_verify.segprod.Op U16) (p p' : mach_verify.segprod.Prod) : Prop :=
  ∀ o, r = .Ok o → o ≠ .Done → p'.steps = p.steps

set_option hygiene false in
macro "ss_leaf" : tactic => `(tactic| (
  have e1 := ok_fst h
  have e2 := ok_snd h
  subst e1
  subst e2
  intro o ho hd
  first
    | rfl
    | exact absurd ho (from_residual_ne ‹_› _)
    | (cases ho; done)
    | (cases ho; exact absurd rfl hd)))

set_option hygiene false in
macro "ss_auto" : tactic => `(tactic| (
  repeat' (first
    | ss_leaf
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h2⟩ := h
       (try simp only [uncurry_eq] at h2)
       (try simp only at h2)
       have h := h2
       clear h2)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

/-- **`packed_export_call`** leaves `p` unchanged. -/
private theorem packed_export_call_p {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {atoms : Slice String} {m f n : U32}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.packed_export_call p mf ar pos s atoms m f n = ok (r, p', ar')) :
    p' = p := by
  unfold mach_verify.segprod.packed_export_call at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases h1 : i ≥ Slice.len atoms
  · rw [if_pos h1] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; exact e.2.1.symm
  rw [if_neg h1] at h
  obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases h2 : i2 ≥ Slice.len atoms
  · rw [if_pos h2] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; exact e.2.1.symm
  rw [if_neg h2] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hb : b = true
  · rw [if_pos hb] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; exact e.2.1.symm
  rw [if_neg hb] at h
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
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; exact e.2.1.symm
  rw [if_neg harg] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hb1 : b1 = true
  swap
  · rw [if_neg hb1] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; exact e.2.1.symm
  rw [if_pos hb1] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases cf with
  | Continue val =>
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b3, -, h⟩ := (bind_eq_ok _ _ _).mp h
    by_cases hb3 : b3 = true
    · rw [if_pos hb3] at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; exact e.2.1.symm
    · rw [if_neg hb3] at h
      have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; exact e.2.1.symm
  | Break residual =>
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; exact e.2.1.symm

set_option maxHeartbeats 3000000 in
/-- **A `CallFunc` that does not end the walk pushes nothing**: its `Barrier` is handed back. -/
theorem one_op_len_CallFunc {f n}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc f n) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : SameSteps r p p' := by
  unfold mach_verify.segprod.one_op at h
  simp (config := {maxSteps := 2000000}) only at h
  obtain ⟨t1, ht1, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases e1 : f = t1
  · rw [ite_eq_left e1] at h
    ss_auto
  rw [ite_eq_right e1] at h
  obtain ⟨t2, ht2, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases e2 : f = t2
  · rw [ite_eq_left e2] at h
    obtain ⟨a1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨ok1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases ok1 with
    | none => ss_leaf
    | some k =>
      try dsimp only at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨tb, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases tb
      · rw [ite_eq_right Bool.false_ne_true] at h
        obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases b1
        · rw [ite_eq_right Bool.false_ne_true] at h; ss_leaf
        · rw [ite_eq_left rfl] at h
          obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
          cases b2
          · rw [ite_eq_right Bool.false_ne_true] at h
            obtain ⟨x, hx, h⟩ := (bind_eq_ok _ _ _).mp h
            have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
            have hp := packed_export_call_p (r := x.1) (p' := x.2.1) (ar' := x.2.2) hx
            intro _ _ _
            have hst : x.2.1.steps = p.steps := by
              have := congrArg mach_verify.segprod.Prod.steps hp
              simpa using this
            exact (congrArg mach_verify.segprod.Prod.steps e.2.1.symm).trans hst
          · rw [ite_eq_left rfl] at h
            obtain ⟨own, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨⟨xr, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
            cases xr with
            | Err e =>
              have := Result.ok_injective hcf; subst this
              obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h; ss_leaf
            | Ok val =>
              have := Result.ok_injective hcf; subst this
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; ss_leaf
      · rw [ite_eq_left rfl] at h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases b1
        · rw [ite_eq_right Bool.false_ne_true] at h; ss_leaf
        · rw [ite_eq_left rfl] at h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
          have tail_ret_ss : ∀ {p2 p' : mach_verify.segprod.Prod} {r0 : U32} {ar3 : XA}
              {first1 val1 : U32} {sub : alloc.vec.Vec mach_verify.segprod.Task}
              {r : core.result.Result mach_verify.segprod.Op U16},
              (do
                let n1 ← certcheck_mach.in_reg r0
                let (v1, ar4) ← ssa_sym.sym.Arena.intern ar3 n1
                let v2 ← mach_verify.segprod.one v1
                let (r2, p3) ← mach_verify.segprod.push_end p2 (opt_verify.seg.SegEnd.Return v2)
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue val2 =>
                  let (p4, first2) ← mach_verify.segprod.link p3 first1 val1 val2
                  ok (core.result.Result.Ok mach_verify.segprod.Op.Done, p4, ar4, sp, onPath, first2, val1, sub)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    mach_verify.segprod.Op (core.convert.FromSame U16) residual
                  ok (r3, p3, ar4, sp, onPath, first1, val1, sub)) = ok (r, p', ar', sp', onPath', first', prev', sub') →
              SameSteps r p p' := by
            intro p2 p' r0 ar3 first1 val1 sub r hr
            obtain ⟨_, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
            obtain ⟨⟨_, _⟩, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
            obtain ⟨_, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
            obtain ⟨⟨r2, p3⟩, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
            obtain ⟨cf2, hcf2, hr⟩ := (bind_eq_ok _ _ _).mp hr
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
            cases r2 with
            | Err e =>
              have := Result.ok_injective hcf2; subst this
              obtain ⟨_, hfr, hr⟩ := (bind_eq_ok _ _ _).mp hr
              have e1 := ok_fst hr; subst e1; intro o ho _; exact absurd ho (from_residual_ne hfr _)
            | Ok val2 =>
              have := Result.ok_injective hcf2; subst this
              obtain ⟨⟨_, _⟩, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
              have e1 := ok_fst hr; subst e1; intro o ho hd; cases ho; exact absurd rfl hd
          cases b2
          · rw [ite_eq_right Bool.false_ne_true] at h
            obtain ⟨b3, -, h⟩ := (bind_eq_ok _ _ _).mp h
            cases b3
            · rw [ite_eq_right Bool.false_ne_true] at h; ss_leaf
            · rw [ite_eq_left rfl] at h
              obtain ⟨⟨xr, ar3⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
              simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
              cases xr with
              | Err e =>
                have := Result.ok_injective hcf; subst this
                obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h; ss_leaf
              | Ok val =>
                have := Result.ok_injective hcf; subst this
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨⟨r1, p1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
                simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
                cases r1 with
                | Err e =>
                  have := Result.ok_injective hcf1; subst this
                  obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h
                  have e1 := ok_fst h; subst e1; intro o ho _; exact absurd ho (from_residual_ne hfr _)
                | Ok val1 =>
                  have := Result.ok_injective hcf1; subst this
                  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  obtain ⟨mo, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  cases mo with
                  | FrameExit frame =>
                    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                    obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                    obtain ⟨⟨r2, p3⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                    obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
                    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
                    cases r2 with
                    | Err e =>
                      have := Result.ok_injective hcf2; subst this
                      obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h
                      have e1 := ok_fst h; subst e1; intro o ho _; exact absurd ho (from_residual_ne hfr _)
                    | Ok val2 =>
                      have := Result.ok_injective hcf2; subst this
                      obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                      exact tail_ret_ss h
                  | _ => exact tail_ret_ss h
          · rw [ite_eq_left rfl] at h
            obtain ⟨⟨xr, ar3⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
            cases xr with
            | Err e =>
              have := Result.ok_injective hcf; subst this
              obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h; ss_leaf
            | Ok val =>
              have := Result.ok_injective hcf; subst this
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨⟨r1, p1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
              simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
              cases r1 with
              | Err e =>
                have := Result.ok_injective hcf1; subst this
                obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h
                have e1 := ok_fst h; subst e1; intro o ho _; exact absurd ho (from_residual_ne hfr _)
              | Ok val1 =>
                have := Result.ok_injective hcf1; subst this
                obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨mo, -, h⟩ := (bind_eq_ok _ _ _).mp h
                cases mo with
                | FrameExit frame =>
                  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  obtain ⟨⟨r2, p3⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
                  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
                  cases r2 with
                  | Err e =>
                    have := Result.ok_injective hcf2; subst this
                    obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h
                    have e1 := ok_fst h; subst e1; intro o ho _; exact absurd ho (from_residual_ne hfr _)
                  | Ok val2 =>
                    have := Result.ok_injective hcf2; subst this
                    obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                    exact tail_ret_ss h
                | _ => exact tail_ret_ss h
  · rw [ite_eq_right e2] at h
    ss_auto

end Ops

end BeamcProofs.CertCheck.SegprodTrace
