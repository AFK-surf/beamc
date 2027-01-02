import BeamcProofs.CertCheck.ArmsReach
import BeamcProofs.CertCheck.SegprodBranch
import BeamcProofs.RouteB.E2.Barrier
import BeamcProofs.RouteB.E2.RtRow
import BeamcProofs.RouteB.E2.RtStub

/-!
# The ops an event step comes from (OPEN-SIDE, SEGPROD, P4)

An event step (`ArmsReach.Plain`: a barrier or a collection; the producer pushes no `Stutter` and no `Join`) was
pushed, or handed back, by a call at a `CallRt` other than `Raise`, a `GrowStack`, a `CallFunc` or a `Jcc` (a cold
stub's): `event_op`. The other ops' new steps are no events (`one_op_ne`, `one_op_ne_Raise`), by `SegprodBranch`'s `New`
with `NotEv` for `NotBr`.

A call at one of these ops, a `Jcc` and the packed resolver's tail call aside, does not end the walk
(`one_op_nd_CallRt`; `EventTgt.rt_step`), and what a `CallFunc` hands back is a `Barrier` (`callFunc_bar`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

/-- No event of the walk (not `ArmsReach.Plain`). -/
def NotEv : StepKind → Prop
  | .Stutter => False
  | .Barrier .. => False
  | .Gc .. => False
  | .Join => False
  | _ => True

theorem not_notEv {k : StepKind} (h : BeamcProofs.CertCheck.ArmsReach.Plain k) : ¬ NotEv k := by
  cases k <;> simp_all [NotEv, BeamcProofs.CertCheck.ArmsReach.Plain]

/-- The step a call hands back is no event. -/
abbrev StepNE (r : core.result.Result mach_verify.segprod.Op U16) : Prop :=
  ∀ k ws, r = .Ok (.Step k ws) → NotEv k

theorem push_end_ne {p p' : mach_verify.segprod.Prod} {e : opt_verify.seg.SegEnd}
    {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.push_end p e = ok (r, p')) : New NotEv p p' := by
  rcases push_end_ok h with ⟨-, rfl⟩ | ⟨i, -, -, hs, -, -⟩
  · exact .refl _
  · exact .of_append (push_end_ext h) hs rfl trivial

theorem push_edge_ne {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {block : U32} {s : I64} {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.push_edge p mf block s = ok (r, p')) : New NotEv p p' := by
  unfold mach_verify.segprod.push_edge at h
  obtain ⟨i, -, h1⟩ := (bind_eq_ok _ _ _).mp h
  split at h1
  · cases Result.ok_injective h1
    exact .refl _
  · exact push_end_ne h1

/-! ## `ne_auto`: `new_auto` and `nb_auto` for `NotEv` -/

set_option hygiene false in
macro "ne_step" : tactic => `(tactic| (
  first
    | refine (push_step_new hx trivial).trans ?_
    | refine (push_end_ne hx).trans ?_
    | refine (push_edge_ne hx).trans ?_
    | refine (link_new hx).trans ?_
    | refine (excb_new hx).trans ?_
    | refine (call_ind_new hx).trans ?_
    | skip))

set_option hygiene false in
macro "ne_peel" : tactic => `(tactic| (
  rw [bind_eq_ok] at h
  obtain ⟨x, hx, h2⟩ := h
  try simp only [uncurry_eq] at h2
  (try (split at hx <;> (have ehx := Result.ok_injective hx; subst ehx))) <;>
    (ne_step
     have h := h2
     clear h2)))

set_option hygiene false in
macro "ne_auto" : tactic => `(tactic| (
  repeat' (first
    | new_leaf
    | ne_peel
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

set_option hygiene false in
macro "sne_leaf" : tactic => `(tactic| (
  have e := ok_fst h
  subst e
  intro k ws hk
  first
    | (cases hk; done)
    | exact absurd hk (from_residual_ne ‹_› _)
    | exact (‹StepNE _›) k ws hk
    | (cases hk; trivial)))

set_option hygiene false in
macro "sne_base" : tactic => `(tactic| (
  repeat' (first
    | sne_leaf
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h⟩ := h
       try simp only [uncurry_eq] at h)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

theorem float_un_ne {p : Prod'} {ar : XA} {code : U32} {dst src : U8} {s : I64}
    {x : core.result.Result mach_verify.segprod.Op U16 × XA}
    (hx : mach_verify.segprod.float_un p ar code dst src s = ok x) : StepNE x.1 := by
  obtain ⟨r, ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.float_un at h
  sne_base

set_option hygiene false in
macro "sne_auto" : tactic => `(tactic| (
  repeat' (first
    | sne_leaf
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h2⟩ := h
       (first
         | (have hso := float_un_ne hx)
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

/-! ## `one_op`, by op -/

set_option maxHeartbeats 1000000 in
theorem one_op_ne_Label {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Label x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_MovRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRR x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_MovRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_Load {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Load x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_Store {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Store x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_Lea {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Lea x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_AluRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRR x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_AluRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRI x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_MulOvf {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MulOvf x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_Shift {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Shift x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_CmpRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRR x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_CmpRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_SetCC {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.SetCC x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_Jmp {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jmp x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_DivRem {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.DivRem x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_TailJmpFunc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpFunc x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_FrameEnter {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameEnter x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_FrameExit {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameExit x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_Ret {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Ret pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_Trap {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Trap pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_LeaSym {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LeaSym x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_PrimDesc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.PrimDesc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_CallInd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallInd x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_TailJmpInd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpInd x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_LoadIdx {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2} {x3}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LoadIdx x0 x1 x2 x3) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_Bswap {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Bswap x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_RorRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.RorRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_FloatBin {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2} {x3}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatBin x0 x1 x2 x3) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_FloatSqrt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatSqrt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_FloatNeg {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatNeg x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_IntToFloat {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.IntToFloat x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_FloatToInt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatToInt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

set_option maxHeartbeats 1000000 in
theorem one_op_ne_FloatCmp {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatCmp x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

/-- **The ops a call pushes an event at.** -/
def EvOp : beamc_core.mach.MachOp → Prop
  | .CallRt _ _ => True
  | .GrowStack _ => True
  | .CallFunc _ _ => True
  | .Jcc _ _ => True
  | _ => False

/-- **No other op's new steps are events.** -/
theorem one_op_ne {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {op : beamc_core.mach.MachOp} (no : ¬ EvOp op)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar op pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : New NotEv p p' ∧ StepNE r := by
  cases op
  · exact one_op_ne_Label h
  · exact one_op_ne_MovRR h
  · exact one_op_ne_MovRI h
  · exact one_op_ne_Load h
  · exact one_op_ne_Store h
  · exact one_op_ne_Lea h
  · exact one_op_ne_AluRR h
  · exact one_op_ne_AluRI h
  · exact one_op_ne_MulOvf h
  · exact one_op_ne_Shift h
  · exact one_op_ne_CmpRR h
  · exact one_op_ne_CmpRI h
  · exact one_op_ne_SetCC h
  · exact one_op_ne_Jmp h
  · exact (no trivial).elim
  · exact one_op_ne_DivRem h
  · exact (no trivial).elim
  · exact (no trivial).elim
  · exact one_op_ne_TailJmpFunc h
  · exact (no trivial).elim
  · exact one_op_ne_FrameEnter h
  · exact one_op_ne_FrameExit h
  · exact one_op_ne_Ret h
  · exact one_op_ne_Trap h
  · exact one_op_ne_LeaSym h
  · exact one_op_ne_PrimDesc h
  · exact one_op_ne_CallInd h
  · exact one_op_ne_TailJmpInd h
  · exact one_op_ne_LoadIdx h
  · exact one_op_ne_Bswap h
  · exact one_op_ne_RorRI h
  · exact one_op_ne_FloatBin h
  · exact one_op_ne_FloatSqrt h
  · exact one_op_ne_FloatNeg h
  · exact one_op_ne_IntToFloat h
  · exact one_op_ne_FloatToInt h
  · exact one_op_ne_FloatCmp h

set_option maxHeartbeats 1000000 in
/-- `CallRt Raise` pushes its `End` only. -/
theorem one_op_ne_Raise {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {k}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .Raise k) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) :
    New NotEv p p' ∧ StepNE r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · ne_auto
  · sne_auto

section Event
variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
  {p0 : mach_verify.segprod.Prod} {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}
  (I : Inv mf sigs atoms p0 steps ar C) {j : Nat} {a : SymStep} (ha : steps[j]? = some a) (hk : ¬ NotEv a.kind)
  {c : Call mf sigs atoms} (hc : C j = some c)
include I ha hk hc

/-- An event step's call has one among its new steps. -/
theorem event_new (n : New NotEv c.pB c.pA ∧ StepNE c.r) : False := by
  obtain ⟨n1, n2⟩ := n
  obtain ⟨c1, h1, o, -⟩ := I.get j a ha
  rw [hc] at h1
  cases h1
  refine hk ?_
  have sk : ∀ {k k' : StepKind}, skel k = skel k' → NotEv k → NotEv k' := by
    intro k k' h hn
    cases k <;> cases k' <;> simp_all [skel, NotEv]
  cases o with
  | stepped hr _ same _ => exact sk same.1 (n2 _ _ hr)
  | @inCall lo b hb same _ =>
    have h := (n1.new j b lo hb).2
    refine sk same.1 ?_
    generalize b.kind = k at h ⊢
    cases k <;> simp_all [skel, NotEv]

/-- **An event step's call is at a runtime call, a compiled function's call, a stack growth or a `Jcc`.** -/
theorem event_op : (∃ sym k, c.op = .CallRt sym k ∧ sym ≠ .Raise) ∨ (∃ n, c.op = .GrowStack n) ∨
    (∃ f n, c.op = .CallFunc f n) ∨ ∃ cond l, c.op = .Jcc cond l := by
  have he : EvOp c.op := by
    by_contra no
    exact event_new I ha hk hc (one_op_ne no c.eq)
  cases hop : c.op with
  | CallRt sym k =>
    refine .inl ⟨sym, k, rfl, ?_⟩
    rintro rfl
    have e := c.eq
    rw [hop] at e
    exact event_new I ha hk hc (one_op_ne_Raise e)
  | GrowStack n => exact .inr (.inl ⟨n, rfl⟩)
  | CallFunc f n => exact .inr (.inr (.inl ⟨f, n, rfl⟩))
  | Jcc cond l => exact .inr (.inr (.inr ⟨cond, l, rfl⟩))
  | _ => rw [hop] at he; exact he.elim

end Event

/-! ## What such a call answers -/

/-- Not the end of the walk. -/
abbrev NotDone (r : core.result.Result mach_verify.segprod.Op U16) : Prop := r ≠ .Ok .Done

set_option hygiene false in
macro "nd_leaf" : tactic => `(tactic| (
  have e := ok_fst h
  subst e
  intro hq
  first
    | (cases hq; done)
    | exact absurd hq (from_residual_ne ‹_› _)
    | exact (‹NotDone _›) hq))

set_option hygiene false in
macro "nd_base" : tactic => `(tactic| (
  repeat' (first
    | nd_leaf
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h⟩ := h
       try simp only [uncurry_eq] at h)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

set_option maxHeartbeats 1000000 in
theorem call_bif_direct_nd {p : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction} {atoms : Slice String} {ar : XA}
    {pos : Usize} {s : I64} {x : core.result.Result mach_verify.segprod.Op U16 × XA}
    (hx : mach_verify.segprod.call_bif_direct p mf atoms ar pos s = ok x) : NotDone x.1 := by
  obtain ⟨r, ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.call_bif_direct at h
  nd_base

set_option maxHeartbeats 1000000 in
theorem prim_query_call_nd {p : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction} {ar : XA}
    {pos : Usize} {s : I64} {row : mach_verify.linear.table.AdmittedPrim} {key : alloc.vec.Vec U64}
    {n : U32} {bo : Bool} {x : core.result.Result mach_verify.segprod.Op U16 × XA}
    (hx : mach_verify.segprod.prim_query_call p mf ar pos s row key n bo = ok x) : NotDone x.1 := by
  obtain ⟨r, ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.prim_query_call at h
  nd_base

set_option maxHeartbeats 1000000 in
theorem arith_call_nd {p : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction} {ar : XA}
    {pos : Usize} {s : I64} {row : BeamcCore.Verify.mach_verify.linear.table.RtEntry}
    {x : core.result.Result mach_verify.segprod.Op U16 × XA}
    (hx : mach_verify.segprod.arith_call p mf ar pos s row = ok x) : NotDone x.1 := by
  obtain ⟨r, ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.arith_call at h
  nd_base

theorem rt_row_call_nd {p : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {ar : XA} {pos : Usize} {s : I64} {sym : beamc_core.mach.RtSym}
    {x : core.result.Result mach_verify.segprod.Op U16 × Prod' × XA}
    (h : mach_verify.segprod.rt_row_call p mf sigs ar pos s sym = ok x) : NotDone x.1 := by
  obtain ⟨r, p', ar'⟩ := x
  rintro hr
  dsimp only at hr
  subst hr
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := BeamcProofs.RouteB.E2.rt_row_call_ok h
  rcases h with ⟨_, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩⟩ |
    ⟨_, _, h⟩
  · cases h
  · exact prim_query_call_nd h rfl
  · exact arith_call_nd h rfl

set_option hygiene false in
macro "nd_auto" : tactic => `(tactic| (
  repeat' (first
    | nd_leaf
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h2⟩ := h
       (first
         | (have hso := call_bif_direct_nd hx)
         | (have hso := rt_row_call_nd hx)
         | skip)
       (try simp only [uncurry_eq] at h2)
       (try simp only at h2)
       have h := h2
       clear h2)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

set_option maxHeartbeats 2000000 in
/-- A `CallRt` other than `Raise`, `ApplyMfa`, and `ApplyFun` does not end the walk. -/
theorem one_op_nd_CallRt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {sym : beamc_core.mach.RtSym} {k} (hs : sym ≠ .Raise)
    (ha : sym ≠ .ApplyMfa) (hf : sym ≠ .ApplyFun)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt sym k) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : NotDone r := by
  unfold mach_verify.segprod.one_op at h
  cases sym with
  | Raise => exact absurd rfl hs
  | ApplyMfa => exact absurd rfl ha
  | ApplyFun => exact absurd rfl hf
  | BsStartMatch | BsMatch =>
    obtain ⟨⟨_, _⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    intro hr
    have step : ∀ {mf : BeamcCore.Mach.mach.PhysMachFunction} {p : mach_verify.segprod.Prod}
        {ar ar' : XA} {pos : Usize} {s : I64} {op : U32} {collects : Bool}
        {r : core.result.Result mach_verify.segprod.Op U16},
        mach_verify.segprod.bs_call p mf ar pos s op collects = ok (r, ar') →
        ∀ q, r ≠ .Ok (.Event q) := by
      intro mf p ar ar' pos s op collects r hx q hq
      unfold mach_verify.segprod.bs_call at hx
      have body : ∀ {r}, (do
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
                (alloc.vec.Vec.new opt_verify.seg.Loc)) ws1), ar3)) = ok (r, ar') → r ≠ .Ok (.Event q) := by
        intro r hb he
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
          have e' := Result.ok_injective hb; simp only [Prod.mk.injEq] at e'; cases (e'.1.trans he)
        · simp only [↓reduceIte] at hb
          obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨o, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          cases o with
          | none => have e' := Result.ok_injective hb; simp only [Prod.mk.injEq] at e'; cases (e'.1.trans he)
          | some c =>
            obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
            obtain ⟨o1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
            cases o1 with
            | none => have e' := Result.ok_injective hb; simp only [Prod.mk.injEq] at e'; cases (e'.1.trans he)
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
              have e' := Result.ok_injective hb; simp only [Prod.mk.injEq] at e'; cases (e'.1.trans he)
      split at hx
      · split at hx
        · have e' := Result.ok_injective hx; simp only [Prod.mk.injEq] at e'; cases (e'.1.trans hq)
        · exact body hx hq
      · exact body hx hq
    exact step h1 _ hr
  | _ =>
    try simp only at h
    nd_auto

/-- **What a `CallFunc` hands back is a `Barrier`.** -/
abbrev StepBar (r : core.result.Result mach_verify.segprod.Op U16) : Prop :=
  ∀ k ws, r = .Ok (.Step k ws) → ∃ op imm args roots, k = .Barrier op imm args roots

set_option hygiene false in
macro "bar_leaf" : tactic => `(tactic| (
  have e := ok_fst h
  subst e
  intro k ws hk
  first
    | (cases hk; done)
    | exact absurd hk (from_residual_ne ‹_› _)
    | exact (‹StepBar _›) k ws hk
    | (cases hk; exact ⟨_, _, _, _, rfl⟩)))

set_option hygiene false in
macro "bar_auto" : tactic => `(tactic| (
  repeat' (first
    | bar_leaf
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h2⟩ := h
       (first
         | (have hso := call_bif_direct_bar hx)
         | (have hso := packed_export_call_bar hx)
         | skip)
       (try simp only [uncurry_eq] at h2)
       (try simp only at h2)
       have h := h2
       clear h2)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

set_option maxHeartbeats 1000000 in
theorem call_bif_direct_bar {p : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction} {atoms : Slice String} {ar : XA}
    {pos : Usize} {s : I64} {x : core.result.Result mach_verify.segprod.Op U16 × XA}
    (hx : mach_verify.segprod.call_bif_direct p mf atoms ar pos s = ok x) : StepBar x.1 := by
  obtain ⟨r, ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.call_bif_direct at h
  repeat' (first
    | bar_leaf
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h⟩ := h
       try simp only [uncurry_eq] at h)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))

set_option maxHeartbeats 3000000 in
/-- **`apply_tail`** (`CallRt ApplyMfa`/`ApplyFun` before a tail jump) hands no step back. -/
theorem apply_mfa_tail_bar {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : XA} {pos : Usize} {s : I64} {first prev : U32} {op : U32} {lead : Usize}
    {x : core.result.Result mach_verify.segprod.Op U16 × mach_verify.segprod.Prod × XA × U32 × U32}
    (hx : mach_verify.segprod.apply_tail p mf ar pos s first prev op lead = ok x) : StepBar x.1 := by
  obtain ⟨r, p', ar', first', prev'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.apply_tail at h
  bar_auto

/-- **`apply_call`** (`CallRt ApplyMfa`/`ApplyFun` before a `CallInd`) hands back a `Barrier`. -/
theorem apply_mfa_call_bar {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : XA} {pos : Usize} {s : I64} {op : U32} {lead : Usize}
    {x : core.result.Result mach_verify.segprod.Op U16 × mach_verify.segprod.Prod × XA}
    (hx : mach_verify.segprod.apply_call p mf ar pos s op lead = ok x) : StepBar x.1 := by
  obtain ⟨r, p', ar'⟩ := x
  rcases apply_mfa_call_cases hx with ⟨⟨e, rfl⟩, -⟩ | ⟨_, _, _, rfl, -⟩
  · exact nofun
  · exact fun k ws hk => by cases hk; exact ⟨_, _, _, _, rfl⟩

/-- **`packed_export_call`** returns a `Barrier` (or an error). -/
private theorem packed_export_call_bar {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : XA} {pos : Usize} {s : I64} {atoms : Slice String} {m f n : U32}
    {x : core.result.Result mach_verify.segprod.Op U16 × mach_verify.segprod.Prod × XA}
    (hx : mach_verify.segprod.packed_export_call p mf ar pos s atoms m f n = ok x) :
    StepBar x.1 := by
  obtain ⟨r, p', ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.packed_export_call at h
  obtain ⟨i, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases h1 : i ≥ Slice.len atoms
  · rw [if_pos h1] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -, -⟩ := e; exact nofun
  rw [if_neg h1] at h
  obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases h2 : i2 ≥ Slice.len atoms
  · rw [if_pos h2] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -, -⟩ := e; exact nofun
  rw [if_neg h2] at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hb : b = true
  · rw [if_pos hb] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -, -⟩ := e; exact nofun
  rw [if_neg hb] at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨o_arg, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases harg : core.option.Option.is_some o_arg = true
  · rw [if_pos harg] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -, -⟩ := e; exact nofun
  rw [if_neg harg] at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hb1 : b1 = true
  swap
  · rw [if_neg hb1] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -, -⟩ := e; exact nofun
  rw [if_pos hb1] at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨cf, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases cf with
  | Continue val =>
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -, -⟩ := e
    exact fun k ws hk => by cases hk; exact ⟨_, _, _, _, rfl⟩
  | Break residual =>
    obtain ⟨r1, hr1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -, -⟩ := e
    exact fun k ws hk => absurd hk (from_residual_ne hr1 _)

set_option maxHeartbeats 2000000 in
theorem callFunc_bar {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {f n}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc f n) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : StepBar r := by
  unfold mach_verify.segprod.one_op at h
  simp (config := {maxSteps := 2000000}) only at h
  obtain ⟨t1, ht1, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases e1 : f = t1
  · rw [if_pos e1] at h
    obtain ⟨⟨r1, ar1⟩, hcb, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := ok_fst h; subst e
    exact call_bif_direct_bar hcb
  rw [if_neg e1] at h
  obtain ⟨t2, ht2, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases e2 : f = t2
  · rw [if_pos e2] at h
    obtain ⟨a1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨ok1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases ok1 with
    | none => bar_leaf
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
        · rw [ite_eq_right Bool.false_ne_true] at h; bar_leaf
        · rw [ite_eq_left rfl] at h
          obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
          cases b2
          · rw [ite_eq_right Bool.false_ne_true] at h
            obtain ⟨x, hx, h⟩ := (bind_eq_ok _ _ _).mp h
            have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
            rw [← e.1]
            exact packed_export_call_bar hx
          · rw [ite_eq_left rfl] at h
            obtain ⟨⟨xr, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
            cases xr with
            | Err e =>
              have := Result.ok_injective hcf; subst this
              obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h; bar_leaf
            | Ok val =>
              have := Result.ok_injective hcf; subst this
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h; bar_leaf
      · rw [ite_eq_left rfl] at h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases b1
        · rw [ite_eq_right Bool.false_ne_true] at h; bar_leaf
        · rw [ite_eq_left rfl] at h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
          have tail_ret_bar : ∀ {p2 p' : mach_verify.segprod.Prod} {r0 : U32} {ar3 : XA}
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
              StepBar r := by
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
              have e := ok_fst hr; subst e; intro k ws hk; exact absurd hk (from_residual_ne hfr _)
            | Ok val2 =>
              have := Result.ok_injective hcf2; subst this
              obtain ⟨⟨_, _⟩, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
              have e := ok_fst hr; subst e; intro k ws hk; cases hk
          cases b2
          · rw [ite_eq_right Bool.false_ne_true] at h
            obtain ⟨b3, -, h⟩ := (bind_eq_ok _ _ _).mp h
            cases b3
            · rw [ite_eq_right Bool.false_ne_true] at h; bar_leaf
            · rw [ite_eq_left rfl] at h
              obtain ⟨⟨xr, ar3⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
              simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
              cases xr with
              | Err e =>
                have := Result.ok_injective hcf; subst this
                obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h; bar_leaf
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
                  obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h; bar_leaf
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
                      obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h; bar_leaf
                    | Ok val2 =>
                      have := Result.ok_injective hcf2; subst this
                      obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                      exact tail_ret_bar h
                  | _ => exact tail_ret_bar h
          · rw [ite_eq_left rfl] at h
            obtain ⟨⟨xr, ar3⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
            cases xr with
            | Err e =>
              have := Result.ok_injective hcf; subst this
              obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h; bar_leaf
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
                obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h; bar_leaf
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
                    obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h; bar_leaf
                  | Ok val2 =>
                    have := Result.ok_injective hcf2; subst this
                    obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                    exact tail_ret_bar h
                | _ => exact tail_ret_bar h
  · rw [if_neg e2] at h
    bar_auto

end BeamcProofs.CertCheck.SegprodTrace
