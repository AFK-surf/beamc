import BeamcProofs.CertCheck.SegprodBifCmp
import BeamcProofs.CertCheck.SegprodBranch
import BeamcProofs.CertCheck.TailFirst

/-!
# Which op a segment's call barrier comes from (CUT-P-CALLEE; LV)

The producer makes a `Barrier` at a `CallFunc` and a `CallRt` only (`bar_from`), and one of operation `B_CALL_DIRECT` at
a `CallFunc` of a compiled function only (`direct_from`): a `CallFunc` of a thunk makes a `B_CALL_BIF` or is refused,
and no runtime call's barrier has that number. So the op of the walk's current call is read off the step's barrier
there: `CallClause.lean` (`.call`) and `RtcallClause.lean` (`.rtcall`) in `RouteB/Checker` read it off `StepW`'s step
kinds. An inline collection point makes none (`bar_not_gc`).

As in `SegprodBranch`: a call keeps the old steps, and `New Q` says what kinds the steps it adds are of.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.SegprodBifCmp (bar_op_eq RowSym' one_op_callRt_row')

/-- Not a barrier. -/
def NotBar : StepKind → Prop
  | .Barrier _ _ _ _ => False
  | _ => True

/-- A barrier only of a builtin's call, a dynamic tail apply, or a tail fun call. -/
def BifOnly : StepKind → Prop
  | .Barrier b _ _ _ =>
    b = mach_verify.segprod.B_CALL_BIF ∨ b = mach_verify.segprod.B_TAIL_APPLY ∨ b = mach_verify.segprod.B_TAIL_FUN
  | _ => True

/-! ## New steps, for any `Q` of the kinds pushed inside a call -/

section NewQ
variable {Q : StepKind → Prop}

theorem push_end_newQ (hq : Q .End) {p p' : mach_verify.segprod.Prod} {e : opt_verify.seg.SegEnd}
    {r : core.result.Result U32 U16} (h : mach_verify.segprod.push_end p e = ok (r, p')) : New Q p p' := by
  rcases push_end_ok h with ⟨-, rfl⟩ | ⟨i, -, -, hs, -, -⟩
  · exact .refl _
  · exact .of_append (push_end_ext h) hs rfl hq

theorem push_edge_newQ (hq : Q .End) {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {block : U32} {s : I64} {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.push_edge p mf block s = ok (r, p')) : New Q p p' := by
  unfold mach_verify.segprod.push_edge at h
  obtain ⟨i, -, h1⟩ := (bind_eq_ok _ _ _).mp h
  split at h1
  · cases Result.ok_injective h1
    exact .refl _
  · exact push_end_newQ hq h1

theorem push_rt_clobbers_newQ (hq : Q .Float) {p p' : mach_verify.segprod.Prod} {first prev first' prev' : U32}
    {keep : Slice U32} {r : core.result.Result Unit U16}
    (h : mach_verify.segprod.push_rt_clobbers p first prev keep = ok (r, p', first', prev')) : New Q p p' := by
  unfold mach_verify.segprod.push_rt_clobbers at h
  obtain ⟨ws, -, h1⟩ := (bind_eq_ok _ _ _).mp h
  clear h
  obtain ⟨w, -, h2⟩ := (bind_eq_ok _ _ _).mp h1
  obtain ⟨ws1, -, h3⟩ := (bind_eq_ok _ _ _).mp h2
  obtain ⟨⟨r1, p1⟩, hp1, h4⟩ := (bind_eq_ok _ _ _).mp h3
  clear h1 h2 h3
  have e1 : New Q p p1 := push_step_new hp1 hq
  rcases push_step_ok hp1 with ⟨er, -⟩ | ⟨i, er, -⟩
  · subst er
    obtain ⟨cf, hcf, h4a⟩ := (bind_eq_ok _ _ _).mp h4
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have hcf' := Result.ok_injective hcf
    subst hcf'
    obtain ⟨_, _, h5⟩ := (bind_eq_ok _ _ _).mp h4a
    rw [← ok_snd h5]
    exact e1
  · subst er
    obtain ⟨cf, hcf, h4a⟩ := (bind_eq_ok _ _ _).mp h4
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have hcf' := Result.ok_injective hcf
    subst hcf'
    obtain ⟨⟨p2, f2⟩, hp2, h5⟩ := (bind_eq_ok _ _ _).mp h4a
    rw [← ok_snd h5]
    exact e1.trans (link_new hp2)

end NewQ

theorem bif_ne_direct : mach_verify.segprod.B_CALL_BIF ≠ mach_verify.segprod.B_CALL_DIRECT := by
  unfold mach_verify.segprod.B_CALL_BIF mach_verify.segprod.B_CALL_DIRECT; decide
theorem send_ne_direct : mach_verify.segprod.B_SEND ≠ mach_verify.segprod.B_CALL_DIRECT := by
  unfold mach_verify.segprod.B_SEND mach_verify.segprod.B_CALL_DIRECT; decide
theorem bifcmp_ne_direct : mach_verify.segprod.B_BIFCMP ≠ mach_verify.segprod.B_CALL_DIRECT := by
  unfold mach_verify.segprod.B_BIFCMP mach_verify.segprod.B_CALL_DIRECT; decide

theorem apply_ne_direct : mach_verify.segprod.B_TAIL_APPLY ≠ mach_verify.segprod.B_CALL_DIRECT := by
  unfold mach_verify.segprod.B_TAIL_APPLY mach_verify.segprod.B_CALL_DIRECT; decide

theorem callApply_ne_direct : mach_verify.segprod.B_CALL_APPLY ≠ mach_verify.segprod.B_CALL_DIRECT := by
  unfold mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_CALL_DIRECT; decide

theorem callFun_ne_direct : mach_verify.segprod.B_CALL_FUN ≠ mach_verify.segprod.B_CALL_DIRECT := by
  unfold mach_verify.segprod.B_CALL_FUN mach_verify.segprod.B_CALL_DIRECT; decide

theorem tailFun_ne_direct : mach_verify.segprod.B_TAIL_FUN ≠ mach_verify.segprod.B_CALL_DIRECT := by
  unfold mach_verify.segprod.B_TAIL_FUN mach_verify.segprod.B_CALL_DIRECT; decide

set_option hygiene false in
macro "ba_step" : tactic => `(tactic| (
  first
    | refine (push_step_new hx (by first | trivial | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) | exact .inr hop)).trans ?_
    | refine (push_end_newQ trivial hx).trans ?_
    | refine (push_edge_newQ trivial hx).trans ?_
    | refine (link_new hx).trans ?_
    | refine (push_rt_clobbers_newQ trivial hx).trans ?_
    | refine (excb_new hx).trans ?_
    | refine (New.of_len (Ext.resolved _ _) rfl).trans
        ((push_step_new hx (by first | trivial | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) | exact .inr hop)).trans ?_)
    | refine (New.of_len (Ext.resolvedPos _ _ _) rfl).trans
        ((push_step_new hx (by first | trivial | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) | exact .inr hop)).trans ?_)
    | refine (rt_row_call_new hx).trans ?_
    | refine (apply_mfa_tail_bifOnly hx (by first | exact .inl rfl | exact .inr rfl)).trans ?_
    | refine (apply_mfa_call_new hx).trans ?_
    | refine (call_ind_new hx).trans ?_
    | skip))

set_option hygiene false in
macro "ba_peel" : tactic => `(tactic| (
  rw [bind_eq_ok] at h
  obtain ⟨x, hx, h2⟩ := h
  try simp only [uncurry_eq] at h2
  (try (split at hx <;> (have ehx := Result.ok_injective hx; subst ehx))) <;>
    (ba_step
     have h := h2
     clear h2)))

set_option hygiene false in
macro "ba_auto" : tactic => `(tactic| (
  repeat' (first
    | new_leaf
    | ba_peel
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

/-! ## The step a call hands back is no barrier -/

/-- The step a call hands back to the walk (`Step kind ws`) is no barrier. -/
abbrev StepNBar (r : core.result.Result mach_verify.segprod.Op U16) : Prop :=
  ∀ k ws, r = .Ok (.Step k ws) → NotBar k

set_option hygiene false in
macro "sb_leaf" : tactic => `(tactic| (
  have e := ok_fst h
  subst e
  intro k ws hk
  first
    | (cases hk; done)
    | exact absurd hk (from_residual_ne ‹_› _)
    | exact (‹StepNBar _›) k ws hk
    | (cases hk; trivial)))

set_option hygiene false in
macro "sb_base" : tactic => `(tactic| (
  repeat' (first
    | sb_leaf
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h⟩ := h
       try simp only [uncurry_eq] at h)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

theorem float_un_nBar {p : mach_verify.segprod.Prod} {ar : XA} {code : U32} {dst src : U8} {s : I64}
    {x : core.result.Result mach_verify.segprod.Op U16 × XA}
    (hx : mach_verify.segprod.float_un p ar code dst src s = ok x) : StepNBar x.1 := by
  obtain ⟨r, ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.float_un at h
  sb_base

set_option hygiene false in
macro "sb_auto" : tactic => `(tactic| (
  repeat' (first
    | sb_leaf
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h2⟩ := h
       (first
        | (have hso := float_un_nBar hx)
        | (rcases call_ind_cases hx with ⟨e0, rfl⟩ | ⟨i0, rfl⟩)
        | skip) <;>
         (try simp only [uncurry_eq] at h2
          try simp only at h2
          have h := h2
          clear h2))
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

/-! ## Every op but `Jcc`, `CallFunc` and `CallRt` -/

/-- **A call of `op` adds no barrier** and hands back none. -/
def OpNBar (op : beamc_core.mach.MachOp) : Prop :=
  ∀ {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {ar ar' : XA} {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16},
    mach_verify.segprod.one_op p mf sigs atoms ar op pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub') → New NotBar p p' ∧ StepNBar r

set_option hygiene false in
macro "op_nbar" : tactic => `(tactic| (
  unfold OpNBar
  intro p p' mf sigs atoms ar ar' pos start sp sp' onPath onPath' first prev first' prev' sub sub' r h
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ba_auto
  · sb_auto))

set_option maxHeartbeats 1000000 in
theorem opNBar_Label {x0} : OpNBar (.Label x0) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_MovRR {x0} {x1} : OpNBar (.MovRR x0 x1) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_MovRI {x0} {x1} : OpNBar (.MovRI x0 x1) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_Load {x0} {x1} {x2} : OpNBar (.Load x0 x1 x2) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_Store {x0} {x1} {x2} : OpNBar (.Store x0 x1 x2) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_Lea {x0} {x1} {x2} : OpNBar (.Lea x0 x1 x2) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_AluRR {x0} {x1} {x2} : OpNBar (.AluRR x0 x1 x2) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_AluRI {x0} {x1} {x2} : OpNBar (.AluRI x0 x1 x2) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_MulOvf {x0} {x1} : OpNBar (.MulOvf x0 x1) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_Shift {x0} {x1} {x2} : OpNBar (.Shift x0 x1 x2) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_CmpRR {x0} {x1} : OpNBar (.CmpRR x0 x1) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_CmpRI {x0} {x1} : OpNBar (.CmpRI x0 x1) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_SetCC {x0} {x1} : OpNBar (.SetCC x0 x1) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_Jmp {x0} : OpNBar (.Jmp x0) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_DivRem {x0} : OpNBar (.DivRem x0) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_TailJmpFunc {x0} : OpNBar (.TailJmpFunc x0) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_GrowStack {x0} : OpNBar (.GrowStack x0) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_FrameEnter {x0} : OpNBar (.FrameEnter x0) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_FrameExit {x0} : OpNBar (.FrameExit x0) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_Ret : OpNBar .Ret := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_Trap : OpNBar .Trap := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_LeaSym {x0} {x1} : OpNBar (.LeaSym x0 x1) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_PrimDesc {x0} {x1} : OpNBar (.PrimDesc x0 x1) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_CallInd {x0} {x1} : OpNBar (.CallInd x0 x1) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_TailJmpInd {x0} : OpNBar (.TailJmpInd x0) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_LoadIdx {x0} {x1} {x2} {x3} : OpNBar (.LoadIdx x0 x1 x2 x3) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_Bswap {x0} {x1} : OpNBar (.Bswap x0 x1) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_RorRI {x0} {x1} : OpNBar (.RorRI x0 x1) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_FloatBin {x0} {x1} {x2} {x3} : OpNBar (.FloatBin x0 x1 x2 x3) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_FloatSqrt {x0} {x1} : OpNBar (.FloatSqrt x0 x1) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_FloatNeg {x0} {x1} : OpNBar (.FloatNeg x0 x1) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_IntToFloat {x0} {x1} : OpNBar (.IntToFloat x0 x1) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_FloatToInt {x0} {x1} : OpNBar (.FloatToInt x0 x1) := by op_nbar

set_option maxHeartbeats 1000000 in
theorem opNBar_FloatCmp {x0} {x1} : OpNBar (.FloatCmp x0 x1) := by op_nbar

theorem op_nBar {op : beamc_core.mach.MachOp} (nc : ∀ cond l, op ≠ .Jcc cond l) (nf : ∀ f n, op ≠ .CallFunc f n)
    (nr : ∀ s n, op ≠ .CallRt s n) : OpNBar op := by
  cases op
  · exact opNBar_Label
  · exact opNBar_MovRR
  · exact opNBar_MovRI
  · exact opNBar_Load
  · exact opNBar_Store
  · exact opNBar_Lea
  · exact opNBar_AluRR
  · exact opNBar_AluRI
  · exact opNBar_MulOvf
  · exact opNBar_Shift
  · exact opNBar_CmpRR
  · exact opNBar_CmpRI
  · exact opNBar_SetCC
  · exact opNBar_Jmp
  · exact (nc _ _ rfl).elim
  · exact opNBar_DivRem
  · exact (nf _ _ rfl).elim
  · exact (nr _ _ rfl).elim
  · exact opNBar_TailJmpFunc
  · exact opNBar_GrowStack
  · exact opNBar_FrameEnter
  · exact opNBar_FrameExit
  · exact opNBar_Ret
  · exact opNBar_Trap
  · exact opNBar_LeaSym
  · exact opNBar_PrimDesc
  · exact opNBar_CallInd
  · exact opNBar_TailJmpInd
  · exact opNBar_LoadIdx
  · exact opNBar_Bswap
  · exact opNBar_RorRI
  · exact opNBar_FloatBin
  · exact opNBar_FloatSqrt
  · exact opNBar_FloatNeg
  · exact opNBar_IntToFloat
  · exact opNBar_FloatToInt
  · exact opNBar_FloatCmp

/-! ## `CallFunc` and `CallRt` -/

/-- **The only barrier a call of `op` pushes** before the step it hands back is a builtin's call's or a
dynamic tail apply's. -/
def OpBifOnly (op : beamc_core.mach.MachOp) : Prop :=
  ∀ {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {ar ar' : XA} {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16},
    mach_verify.segprod.one_op p mf sigs atoms ar op pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub') → New BifOnly p p'

set_option hygiene false in
macro "op_bif_only" : tactic => `(tactic| (
  unfold OpBifOnly
  intro p p' mf sigs atoms ar ar' pos start sp sp' onPath onPath' first prev first' prev' sub sub' r h
  unfold mach_verify.segprod.one_op at h
  simp only at h
  ba_auto))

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
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; exact e.2.1.symm
  | Break residual =>
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; exact e.2.1.symm

set_option maxHeartbeats 3000000 in
theorem opBifOnly_CallFunc {x0} {x1} : OpBifOnly (.CallFunc x0 x1) := by
  unfold OpBifOnly
  intro p p' mf sigs atoms ar ar' pos start sp sp' onPath onPath' first prev first' prev' sub sub' r h
  unfold mach_verify.segprod.one_op at h
  simp (config := {maxSteps := 2000000}) only at h
  obtain ⟨t1, ht1, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases e1 : x0 = t1
  · rw [if_pos e1] at h
    ba_auto
  rw [if_neg e1] at h
  obtain ⟨t2, ht2, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases e2 : x0 = t2
  · rw [if_pos e2] at h
    obtain ⟨a1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨ok1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases ok1 with
    | none =>
      have e := ok_snd h; subst e; exact New.refl _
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
        · rw [ite_eq_right Bool.false_ne_true] at h
          rw [← ok_snd h]; exact New.of_len (Ext.resolvedPos _ _ _) rfl
        · rw [ite_eq_left rfl] at h
          obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
          cases b2
          · rw [ite_eq_right Bool.false_ne_true] at h
            obtain ⟨x, hx, h⟩ := (bind_eq_ok _ _ _).mp h
            have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
            have hp := packed_export_call_p (r := x.1) (p' := x.2.1) (ar' := x.2.2) hx
            rw [e.2.1.symm.trans hp]
            exact New.of_len (Ext.resolvedPos _ _ _) rfl
          · rw [ite_eq_left rfl] at h
            obtain ⟨⟨xr, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
            cases xr with
            | Ok val =>
              have := Result.ok_injective hcf; subst this
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              rw [← ok_snd h]; exact New.of_len (Ext.resolvedPos _ _ _) rfl
            | Err e =>
              have := Result.ok_injective hcf; subst this
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              rw [← ok_snd h]; exact New.of_len (Ext.resolvedPos _ _ _) rfl
      · rw [ite_eq_left rfl] at h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases b1
        · rw [ite_eq_right Bool.false_ne_true] at h
          rw [← ok_snd h]; exact New.of_len (Ext.resolvedPos _ _ _) rfl
        · rw [ite_eq_left rfl] at h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
          have finish_tail_ret : ∀ {p2 p' : mach_verify.segprod.Prod} {r0 : U32} {ar3 : XA}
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
              New BifOnly p2 p' := by
            intro p2 p' r0 ar3 first1 val1 sub r hr
            obtain ⟨_, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
            obtain ⟨⟨_, _⟩, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
            obtain ⟨_, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
            obtain ⟨⟨r2, p3⟩, hr2, hr⟩ := (bind_eq_ok _ _ _).mp hr
            have e3 : New BifOnly p2 p3 := push_end_newQ trivial hr2
            obtain ⟨cf2, hcf2, hr⟩ := (bind_eq_ok _ _ _).mp hr
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
            cases r2 with
            | Err e =>
              have := Result.ok_injective hcf2; subst this
              obtain ⟨_, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
              rw [← ok_snd hr]; exact e3
            | Ok val2 =>
              have := Result.ok_injective hcf2; subst this
              obtain ⟨⟨p4, first2⟩, hlk2, hr⟩ := (bind_eq_ok _ _ _).mp hr
              rw [← ok_snd hr]; exact e3.trans (link_new hlk2)
          cases b2
          · rw [ite_eq_right Bool.false_ne_true] at h
            obtain ⟨b3, -, h⟩ := (bind_eq_ok _ _ _).mp h
            cases b3
            · rw [ite_eq_right Bool.false_ne_true] at h
              rw [← ok_snd h]; exact New.of_len (Ext.resolvedPos _ _ _) rfl
            · rw [ite_eq_left rfl] at h
              obtain ⟨⟨xr, ar3⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
              simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
              cases xr with
              | Err e =>
                have := Result.ok_injective hcf; subst this
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                rw [← ok_snd h]; exact New.of_len (Ext.resolvedPos _ _ _) rfl
              | Ok val =>
                have := Result.ok_injective hcf; subst this
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨⟨r1, p1⟩, hp1, h⟩ := (bind_eq_ok _ _ _).mp h
                have e1 : New BifOnly p p1 := (New.of_len (Ext.resolvedPos _ _ _) rfl).trans (push_step_new hp1 (by simp [BifOnly, skel]))
                obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
                simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
                cases r1 with
                | Err e =>
                  have := Result.ok_injective hcf1; subst this
                  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  rw [← ok_snd h]; exact e1
                | Ok val1 =>
                  have := Result.ok_injective hcf1; subst this
                  obtain ⟨⟨p2, first1⟩, hlk1, h⟩ := (bind_eq_ok _ _ _).mp h
                  have e2 := e1.trans (link_new hlk1)
                  obtain ⟨mo, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  cases mo with
                  | FrameExit frame =>
                    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                    obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                    obtain ⟨⟨r2, p3⟩, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
                    have e3 := e2.trans (push_step_new hr2 trivial)
                    obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
                    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
                    cases r2 with
                    | Err e =>
                      have := Result.ok_injective hcf2; subst this
                      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                      rw [← ok_snd h]; exact e3
                    | Ok val2 =>
                      have := Result.ok_injective hcf2; subst this
                      obtain ⟨⟨p4, first2⟩, hlk2, h⟩ := (bind_eq_ok _ _ _).mp h
                      exact (e3.trans (link_new hlk2)).trans (finish_tail_ret h)
                  | _ => exact e2.trans (finish_tail_ret h)
          · rw [ite_eq_left rfl] at h
            obtain ⟨⟨xr, ar3⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
            cases xr with
            | Err e =>
              have := Result.ok_injective hcf; subst this
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              rw [← ok_snd h]; exact New.of_len (Ext.resolvedPos _ _ _) rfl
            | Ok val =>
              have := Result.ok_injective hcf; subst this
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨⟨r1, p1⟩, hp1, h⟩ := (bind_eq_ok _ _ _).mp h
              have e1 : New BifOnly p p1 := (New.of_len (Ext.resolvedPos _ _ _) rfl).trans (push_step_new hp1 (by simp [BifOnly, skel]))
              obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
              simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
              cases r1 with
              | Err e =>
                have := Result.ok_injective hcf1; subst this
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                rw [← ok_snd h]; exact e1
              | Ok val1 =>
                have := Result.ok_injective hcf1; subst this
                obtain ⟨⟨p2, first1⟩, hlk1, h⟩ := (bind_eq_ok _ _ _).mp h
                have e2 := e1.trans (link_new hlk1)
                obtain ⟨mo, -, h⟩ := (bind_eq_ok _ _ _).mp h
                cases mo with
                | FrameExit frame =>
                  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  obtain ⟨⟨r2, p3⟩, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
                  have e3 := e2.trans (push_step_new hr2 trivial)
                  obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
                  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
                  cases r2 with
                  | Err e =>
                    have := Result.ok_injective hcf2; subst this
                    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                    rw [← ok_snd h]; exact e3
                  | Ok val2 =>
                    have := Result.ok_injective hcf2; subst this
                    obtain ⟨⟨p4, first2⟩, hlk2, h⟩ := (bind_eq_ok _ _ _).mp h
                    exact (e3.trans (link_new hlk2)).trans (finish_tail_ret h)
                | _ => exact e2.trans (finish_tail_ret h)
  · rw [if_neg e2] at h
    ba_auto

set_option maxHeartbeats 3000000 in
/-- **`apply_tail`** (`CallRt ApplyMfa`/`ApplyFun` before a tail jump) pushes its own barrier only. -/
theorem apply_mfa_tail_bifOnly {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {first prev first' prev' : U32} {op : U32} {lead : Usize}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.apply_tail p mf ar pos s first prev op lead = ok (r, p', ar', first', prev'))
    (hop : op = mach_verify.segprod.B_TAIL_APPLY ∨ op = mach_verify.segprod.B_TAIL_FUN) :
    New BifOnly p p' := by
  unfold mach_verify.segprod.apply_tail at h
  ba_auto

set_option maxHeartbeats 3000000 in
theorem opBifOnly_CallRt {x0} {x1} : OpBifOnly (.CallRt x0 x1) := by op_bif_only

set_option maxHeartbeats 2000000 in
/-- `RT_ENTRIES`' `Fresh` and `Arith` rows are no direct call's barrier. -/
theorem rt_entry_step_ne_direct {i : Usize} {e : BeamcCore.Verify.mach_verify.linear.table.RtEntry}
    (h : mach_verify.linear.table.rt_entry_at i = ok e)
    (hf : e.result = BeamcCore.Verify.mach_verify.linear.table.RtResult.Fresh ∨
      e.result = BeamcCore.Verify.mach_verify.linear.table.RtResult.Arith) :
    e.barrier ≠ mach_verify.segprod.B_CALL_DIRECT := by
  unfold mach_verify.linear.table.rt_entry_at at h
  obtain ⟨a, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  unfold Array.index_usize at h
  split at h
  · simp at h
  rename_i x hx
  cases Result.ok_injective h
  have hm : e ∈ a.val := List.mem_of_getElem? hx
  unfold mach_verify.linear.table.RT_ENTRIES at ha
  iterate 4 (obtain ⟨_, _, ha⟩ := (bind_eq_ok _ _ _).mp ha)
  have ea := Result.ok_injective ha
  subst ea
  unfold mach_verify.segprod.B_CALL_DIRECT
  simp [Array.make] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [mach_verify.linear.table.BAR_MAKE_FUN, mach_verify.linear.table.BAR_CALL_FUN,
      mach_verify.linear.table.BAR_PRIM, mach_verify.linear.table.BAR_CALL_APPLY, mach_verify.linear.table.BAR_ADD,
      mach_verify.linear.table.BAR_SUB, mach_verify.linear.table.BAR_MUL]

theorem rt_row_step_ne_direct {nt : BeamcCore.Mach.abi_names.native_thunk.NativeThunk}
    {r : BeamcCore.Verify.mach_verify.linear.table.RtEntry} (h : mach_verify.linear.table.rt_row nt = ok (some r))
    (hf : r.result = BeamcCore.Verify.mach_verify.linear.table.RtResult.Fresh ∨
      r.result = BeamcCore.Verify.mach_verify.linear.table.RtResult.Arith) :
    r.barrier ≠ mach_verify.segprod.B_CALL_DIRECT := by
  unfold mach_verify.linear.table.rt_row mach_verify.linear.table.rt_row_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
    (fun o => ∀ r, o = some r → (r.result = BeamcCore.Verify.mach_verify.linear.table.RtResult.Fresh ∨
      r.result = BeamcCore.Verify.mach_verify.linear.table.RtResult.Arith) →
      r.barrier ≠ mach_verify.segprod.B_CALL_DIRECT)
    (fun _ _ _ _ => trivial) ?_ _ _ trivial h r rfl hf
  intro i y _ step
  unfold mach_verify.linear.table.rt_row_loop.body at step
  obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
  dsimp only at step
  split at step
  · have e := Result.ok_injective step
    simp only [ControlFlow.done.injEq] at e
    subst e
    intro r hr; cases hr
  · obtain ⟨e, he, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · have e' := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e'
      subst e'
      intro r hr hf
      cases hr
      exact rt_entry_step_ne_direct he hf
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step

section Step
variable {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
  {atoms : Slice String} {ar ar' : XA} {pos start : Usize} {sp sp' : I64} {on_path on' : alloc.vec.Vec U32}
  {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {imm : alloc.vec.Vec U64}
  {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : alloc.vec.Vec opt_verify.seg.Write}

/-- **A `CallFunc` that hands back a direct call's barrier calls a compiled function.** -/
theorem step_direct_func {func k : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc func k) pos sp start on_path first prev sub =
      ok (.Ok (.Step (.Barrier mach_verify.segprod.B_CALL_DIRECT imm args roots) ws), p', ar', sp', on',
        first', prev', sub')) : func.val < 4294967040 := by
  by_contra hd
  by_cases hb : mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok func
  · obtain ⟨-, -, hc⟩ := BeamcProofs.RouteB.E2.one_op_callBifDirect hb h
    obtain ⟨_a1, _k, -, -, _m, _f, _n, -, -, _args, _ar1, -, -, _ws, _ar2, _roots, _imm, -, -, -,
      ho⟩ := BeamcProofs.RouteB.E2.call_bif_direct_ok hc
    exact absurd (bar_op_eq ho).symm bif_ne_direct
  by_cases hm : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok func
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hbr⟩ :=
      BeamcProofs.RouteB.E2.one_op_applyMfaPacked_barrier_or_export hm h
    rcases hbr with ⟨hb', -⟩ | ⟨hb', -⟩
    · exact absurd hb'.symm bif_ne_direct
    · exact absurd hb'.symm callApply_ne_direct
  unfold mach_verify.segprod.one_op at h
  obtain ⟨t1, ht1, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases e1 : func = t1
  · subst e1; exact hb ht1
  rw [if_neg e1] at h
  obtain ⟨t2, ht2, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases e2 : func = t2
  · subst e2; exact hm ht2
  rw [if_neg e2] at h
  by_cases hge : func >= 4294967040#u32
  · rw [if_pos hge] at h
    have e := Result.ok_injective h; simp at e
  · apply hge
    simp only [ge_iff_le, not_lt] at hd ⊢
    scalar_tac

/-- **No runtime call hands back a direct call's barrier.** -/
theorem step_direct_rt {sym : beamc_core.mach.RtSym} {k : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt sym k) pos sp start on_path first prev sub =
      ok (.Ok (.Step (.Barrier mach_verify.segprod.B_CALL_DIRECT imm args roots) ws), p', ar', sp', on',
        first', prev', sub')) : False := by
  by_cases hr : RowSym' sym
  · have hrc := one_op_callRt_row' hr h
    obtain ⟨_nt, r, -, hrow, -, -, -, -, hres⟩ := BeamcProofs.RouteB.E2.rt_row_call_ok hrc
    rcases hres with ⟨_, _, -, -, ⟨hf, -, -, _, _, -, -, -, _, _, -, _, _, _, _, -, -, -, ho⟩ |
      ⟨-, -, _, _, _, _, _, _, _, _, -, -, hp, -, -, -, -, -, hq⟩⟩ | ⟨hf, -, ha⟩
    · exact absurd (bar_op_eq ho).symm (rt_row_step_ne_direct hrow (.inl hf))
    · obtain ⟨_, _, _, ho⟩ := BeamcProofs.RouteB.E2.prim_row_call_bar hp hq
      exact absurd (bar_op_eq ho) (by unfold mach_verify.segprod.B_CALL_DIRECT; decide)
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, ho⟩ :=
        BeamcProofs.RouteB.E2.arith_call_ok ha
      exact absurd (bar_op_eq ho).symm (rt_row_step_ne_direct hrow (.inr hf))
  cases sym <;> simp [RowSym', BeamcProofs.RouteB.E2.RowSym] at hr
  case Yield =>
    obtain ⟨_, _, -, -, -, hk, -⟩ := SegprodGcInline.one_op_callRtGc (sym := .Yield) trivial h
    cases hk
  case GcAlloc =>
    obtain ⟨_, _, -, -, -, hk, -⟩ := SegprodGcInline.one_op_callRtGc (sym := .GcAlloc) trivial h
    cases hk
  case Raise =>
    obtain ⟨ho, -⟩ := BeamcProofs.RouteB.E2.one_op_raise h
    cases ho
  case ApplyMfa =>
    obtain ⟨-, -, -, -, _, _, ho⟩ := one_op_applyMfa_step h
    exact absurd (bar_op_eq ho).symm callApply_ne_direct
  case ApplyFun =>
    obtain ⟨-, -, -, -, _, _, ho⟩ := one_op_applyFun_step h
    exact absurd (bar_op_eq ho).symm callFun_ne_direct
  case BifCmp =>
    obtain ⟨-, -, _a3, _ex, _x, _y, _z, _a1, _a2, _ar1, _ar2, _ar3, _ws0, _ar4, _n, _i4, _ar5, _q, _ws1,
      _args, _v, -, -, -, -, -, -, -, -, _e, -, -, -, -, _h0, -, -, -, ho⟩ :=
      BeamcProofs.RouteB.E2.one_op_bifCmp h
    exact absurd (bar_op_eq ho).symm bifcmp_ne_direct
  case Send =>
    obtain ⟨-, -, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, ho⟩ := BeamcProofs.RouteB.E2.one_op_send h
    exact absurd (bar_op_eq ho).symm send_ne_direct
  case BsStartMatch | BsMatch =>
    unfold mach_verify.segprod.one_op at h
    obtain ⟨⟨r1, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, -⟩ := e
    have step : ∀ {mf : BeamcCore.Mach.mach.PhysMachFunction} {p : mach_verify.segprod.Prod}
        {ar ar' : XA} {pos : Usize} {s : I64} {op : U32} {collects : Bool}
        {r : core.result.Result mach_verify.segprod.Op U16} {k ws},
        mach_verify.segprod.bs_call p mf ar pos s op collects = ok (r, ar') →
        r = .Ok (.Step k ws) →
        ∃ imm args roots, k = .Barrier op imm args roots := by
      intro mf p ar ar' pos s op collects r k ws hx hr
      have body : ∀ {r}, (do
        let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 1#usize
        let (ms, ar1) ← mach_verify.segprod.reg p ar i s
        if collects then do
          let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 2#usize
          let o ← mach_verify.segprod.const_before mf pos i1
          match o with
          | none => ok (core.result.Result.Err mach_verify.segprod.ERR_CALLRT, ar1)
          | some c1 => do
            let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 4#usize
            let o1 ← mach_verify.segprod.const_before mf pos i2
            match o1 with
            | none => ok (core.result.Result.Err mach_verify.segprod.ERR_CALLRT, ar1)
            | some f => do
              let imm ← alloc.vec.Vec.push (alloc.vec.Vec.new U64) c1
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
                (alloc.vec.Vec.new opt_verify.seg.Loc)) ws1), ar3)) = ok (r, ar') →
          r = .Ok (.Step k ws) → ∃ imm args roots, k = .Barrier op imm args roots := by
        intro r hb hst
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨⟨_, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        cases collects
        · simp only [Bool.false_eq_true, ↓reduceIte] at hb
          obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨⟨_, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨⟨_, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          have e' := Result.ok_injective hb; simp only [Prod.mk.injEq] at e'
          cases (e'.1.trans hst); exact ⟨_, _, _, rfl⟩
        · simp only [↓reduceIte] at hb
          obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨o, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          cases o with
          | none => have e' := Result.ok_injective hb; simp only [Prod.mk.injEq] at e'; cases (e'.1.trans hst)
          | some c1 =>
            obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
            obtain ⟨o1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
            cases o1 with
            | none => have e' := Result.ok_injective hb; simp only [Prod.mk.injEq] at e'; cases (e'.1.trans hst)
            | some f =>
              obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨⟨_, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
              obtain ⟨⟨_, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
              have e' := Result.ok_injective hb; simp only [Prod.mk.injEq] at e'
              cases (e'.1.trans hst); exact ⟨_, _, _, rfl⟩
      unfold mach_verify.segprod.bs_call at hx
      split at hx
      · split at hx
        · have e' := Result.ok_injective hx; simp only [Prod.mk.injEq] at e'; cases (e'.1.trans hr)
        · exact body hx hr
      · exact body hx hr
    obtain ⟨_, _, _, hbar⟩ := step h1 rfl
    have heq := (opt_verify.seg.StepKind.Barrier.inj hbar).1
    first
      | exact absurd heq (by unfold mach_verify.segprod.B_BS_START mach_verify.segprod.B_CALL_DIRECT; decide)
      | exact absurd heq (by unfold mach_verify.segprod.B_BS_MATCH mach_verify.segprod.B_CALL_DIRECT; decide)

end Step

/-! ## The op of a produced barrier -/

variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
  {p0 : mach_verify.segprod.Prod} {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}

/-- **A produced barrier is a `CallFunc`'s or a `CallRt`'s** (`nc`: no `Jcc` pushes one,
`EmptyArrive.jcc_notBarrier`). -/
theorem bar_from (I : Inv mf sigs atoms p0 steps ar C) {j : Nat} {a : SymStep} (ha : steps[j]? = some a)
    {b : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : a.kind = .Barrier b imm args roots) {c : Call mf sigs atoms} (hc : C j = some c)
    (nc : ∀ cond l, c.op ≠ .Jcc cond l) : (∃ f n, c.op = .CallFunc f n) ∨ ∃ s n, c.op = .CallRt s n := by
  by_contra hno
  rw [not_or] at hno
  obtain ⟨ne, ns⟩ := op_nBar nc (fun f n h => hno.1 ⟨f, n, h⟩) (fun s n h => hno.2 ⟨s, n, h⟩) c.eq
  obtain ⟨c1, hc1, o, -⟩ := I.get j a ha
  rw [hc] at hc1
  cases hc1
  cases o with
  | @stepped kind ws hr hj same pre =>
    have s : skel kind = skel a.kind := same.1
    rw [hk] at s
    have h1 : kind = .Barrier b imm args roots := kind_of_skel s.symm fun _ _ _ h => by cases h
    subst h1
    exact ns _ ws hr
  | @inCall lo b' hb same pre =>
    have s := same.1
    rw [hk] at s
    have q := (ne.new j b' lo hb).2
    rw [s] at q
    exact q

/-- **A produced `B_CALL_DIRECT` barrier is a compiled function's `CallFunc`'s.** -/
theorem direct_from (I : Inv mf sigs atoms p0 steps ar C) {j : Nat} {a : SymStep} (ha : steps[j]? = some a)
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : a.kind = .Barrier mach_verify.segprod.B_CALL_DIRECT imm args roots) {c : Call mf sigs atoms}
    (hc : C j = some c) (nc : ∀ cond l, c.op ≠ .Jcc cond l) :
    ∃ f n, c.op = .CallFunc f n ∧ f.val < 4294967040 := by
  have ops := bar_from I ha hk hc nc
  have e := c.eq
  have ne : New BifOnly c.pB c.pA := by
    rcases ops with ⟨f, n, h⟩ | ⟨s, n, h⟩ <;> rw [h] at e
    · exact opBifOnly_CallFunc e
    · exact opBifOnly_CallRt e
  obtain ⟨c1, hc1, o, -⟩ := I.get j a ha
  rw [hc] at hc1
  cases hc1
  cases o with
  | @stepped kind ws hr hj same pre =>
    have s : skel kind = skel a.kind := same.1
    rw [hk] at s
    have h1 : kind = .Barrier mach_verify.segprod.B_CALL_DIRECT imm args roots :=
      kind_of_skel s.symm fun _ _ _ h => by cases h
    subst h1
    rw [hr] at e
    rcases ops with ⟨f, n, h⟩ | ⟨s, n, h⟩ <;> rw [h] at e
    · exact ⟨f, n, h, step_direct_func e⟩
    · exact (step_direct_rt e).elim
  | @inCall lo b' hb same pre =>
    have s := same.1
    rw [hk] at s
    have q := (ne.new j b' lo hb).2
    rw [s] at q
    rcases (show mach_verify.segprod.B_CALL_DIRECT = _ ∨ mach_verify.segprod.B_CALL_DIRECT = _ ∨
        mach_verify.segprod.B_CALL_DIRECT = _ from q) with e | e | e
    · exact (bif_ne_direct e.symm).elim
    · exact (apply_ne_direct e.symm).elim
    · exact (tailFun_ne_direct e.symm).elim

/-! ## A runtime call's barrier -/

set_option maxHeartbeats 3000000 in
/-- **A `CallRt` but a tail resolver's pushes no barrier** before the step it hands back. -/
theorem callRt_newBar {x0 : beamc_core.mach.RtSym} {x1 : U32} (nm : x0 ≠ .ApplyMfa) (nf : x0 ≠ .ApplyFun)
    {p p' : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32} {first prev first' prev' : U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New NotBar p p' := by
  cases x0 with
  | ApplyMfa => exact absurd rfl nm
  | ApplyFun => exact absurd rfl nf
  | _ =>
    unfold mach_verify.segprod.one_op at h
    simp only at h
    ba_auto

/-- **An inline collection point (`CallRt Yield | GcAlloc`) makes no barrier**: its steps are a `Float` and a `Gc`. -/
theorem bar_not_gc (I : Inv mf sigs atoms p0 steps ar C) {j : Nat} {a : SymStep} (ha : steps[j]? = some a)
    {b : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : a.kind = .Barrier b imm args roots) {c : Call mf sigs atoms} (hc : C j = some c)
    {sym : beamc_core.mach.RtSym} {n : U32} (hop : c.op = .CallRt sym n) : sym ≠ .Yield ∧ sym ≠ .GcAlloc := by
  have e := c.eq
  rw [hop] at e
  by_cases nm : sym = .ApplyMfa
  · rw [nm]
    exact ⟨nofun, nofun⟩
  by_cases nf : sym = .ApplyFun
  · rw [nf]
    exact ⟨nofun, nofun⟩
  have ne : New NotBar c.pB c.pA := callRt_newBar nm nf e
  have gc : ¬ SegprodGcInline.GcSym sym := by
    intro hs
    obtain ⟨c1, hc1, o, -⟩ := I.get j a ha
    rw [hc] at hc1
    cases hc1
    cases o with
    | @stepped kind ws hr hj same pre =>
      have s : skel kind = skel a.kind := same.1
      rw [hk] at s
      have h1 : kind = .Barrier b imm args roots := kind_of_skel s.symm fun _ _ _ h => by cases h
      subst h1
      rw [hr] at e
      obtain ⟨_, _, -, -, -, h, -⟩ := SegprodGcInline.one_op_callRtGc hs e
      cases h
    | @inCall lo b' hb same pre =>
      have s := same.1
      rw [hk] at s
      have q := (ne.new j b' lo hb).2
      rw [s] at q
      exact q
  exact ⟨fun h => gc (by subst h; trivial), fun h => gc (by subst h; trivial)⟩

end BeamcProofs.CertCheck.SegprodTrace
