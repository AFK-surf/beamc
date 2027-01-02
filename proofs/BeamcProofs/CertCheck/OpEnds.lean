import BeamcProofs.CertCheck.SegEnds
import BeamcProofs.CertCheck.SegprodBranch
import BeamcProofs.CertCheck.TailFirst

/-!
# The ops whose call pushes an `End Edge` (EMPTY-STEPS; LV)

The producer pushes an `End` with an `Edge` entry at a cut `Label`, at a `Jmp` and at a `Jcc` only: every other call's
`End` is a return, a tail call, a raise or unreachable (`op_ends`). So, with the segment's ends in the call table
(`EndsInv`), a produced `End` step is of one of the three, or `end_of` reads no `Edge` there (`end_ops`).

The producer half is `NoEdge`, as `SegprodBranch.New`: a call keeps the old steps, and every `End` it adds comes with an
entry that is no `Edge`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

/-! ## New `End` steps -/

/-- Not an `End`. -/
def NotEnd : StepKind → Prop
  | .End => False
  | _ => True

/-- **A producer call's new `End`s are no `Edge`s**: each has an entry of another sort. -/
structure NoEdge (p p' : mach_verify.segprod.Prod) : Prop where
  ext : Ext p p'
  new : ∀ j b, p.steps.val.length ≤ j → p'.steps.val[j]? = some b → b.kind = .End →
    ∃ v e, (v, e) ∈ p'.ends.val ∧ v.val = j ∧ ∀ c ws, e ≠ .Edge c ws

theorem NoEdge.of_new {p p' : mach_verify.segprod.Prod} (h : New NotEnd p p') : NoEdge p p' := by
  refine ⟨h.ext, fun j b hj hb hk => ?_⟩
  have q := (h.new j b hj hb).2
  rw [hk] at q
  exact (show False from q).elim

theorem NoEdge.refl (p : mach_verify.segprod.Prod) : NoEdge p p := .of_new (.refl p)

theorem NoEdge.trans {p1 p2 p3 : mach_verify.segprod.Prod} (h1 : NoEdge p1 p2) (h2 : NoEdge p2 p3) :
    NoEdge p1 p3 := by
  refine ⟨h1.ext.trans h2.ext, fun j b hj hb hk => ?_⟩
  by_cases h : p2.steps.val.length ≤ j
  · exact h2.new j b h hb hk
  · obtain ⟨b2, hb2⟩ : ∃ b2, p2.steps.val[j]? = some b2 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨b', hb', s⟩ := h2.ext.mono.get j b2 hb2
    rw [hb] at hb'
    cases hb'
    have s1 := s.1
    rw [hk] at s1
    obtain ⟨v, e, hm, hv, he⟩ := h1.new j b2 hj hb2 (kind_of_skel s1.symm fun _ _ _ h => by cases h)
    obtain ⟨new, hn, -, -⟩ := h2.ext.ends
    exact ⟨v, e, by rw [hn]; exact List.mem_append_left _ hm, hv, he⟩

theorem push_end_noEdge {p p' : mach_verify.segprod.Prod} {e : opt_verify.seg.SegEnd}
    {r : core.result.Result U32 U16} (h : mach_verify.segprod.push_end p e = ok (r, p'))
    (he : ∀ c ws, e ≠ .Edge c ws) : NoEdge p p' := by
  rcases push_end_ok h with ⟨-, rfl⟩ | ⟨i, -, hi, hs, -, hn⟩
  · exact .refl _
  · refine ⟨push_end_ext h, fun j b hj hb _ => ⟨i, e, by rw [hn]; simp, ?_, he⟩⟩
    have hlt := (List.getElem?_eq_some_iff.mp hb).1
    rw [hs] at hlt
    simp only [List.length_append, List.length_singleton] at hlt
    omega

theorem push_rt_clobbers_noEdge {p p' : mach_verify.segprod.Prod} {first prev first' prev' : U32}
    {keep : Slice U32} {r : core.result.Result Unit U16}
    (h : mach_verify.segprod.push_rt_clobbers p first prev keep = ok (r, p', first', prev')) : NoEdge p p' := by
  unfold mach_verify.segprod.push_rt_clobbers at h
  obtain ⟨ws, -, h1⟩ := (bind_eq_ok _ _ _).mp h
  clear h
  obtain ⟨w, -, h2⟩ := (bind_eq_ok _ _ _).mp h1
  obtain ⟨ws1, -, h3⟩ := (bind_eq_ok _ _ _).mp h2
  obtain ⟨⟨r1, p1⟩, hp1, h4⟩ := (bind_eq_ok _ _ _).mp h3
  clear h1 h2 h3
  have e1 : New NotEnd p p1 := push_step_new hp1 trivial
  refine .of_new ?_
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

/-! ## `oe_auto`: `new_auto` for `NoEdge` -/

set_option hygiene false in
macro "oe_step" : tactic => `(tactic| (
  first
    | refine (NoEdge.of_new (push_step_new hx trivial)).trans ?_
    | refine (push_end_noEdge hx (fun _ _ he => by cases he)).trans ?_
    | refine (NoEdge.of_new (link_new hx)).trans ?_
    | refine (push_rt_clobbers_noEdge hx).trans ?_
    | refine (NoEdge.of_new (excb_new hx)).trans ?_
    | refine (NoEdge.of_new ((New.of_len (Ext.resolvedPos _ _ _) rfl).trans (push_step_new hx trivial))).trans ?_
    | refine (NoEdge.of_new ((New.of_len (Ext.resolvedPos _ _ _) rfl).trans (push_step_new hx trivial))).trans ?_
    | refine (NoEdge.of_new (rt_row_call_new hx)).trans ?_
    | refine (apply_mfa_tail_noEdge hx).trans ?_
    | refine (NoEdge.of_new (apply_mfa_call_new hx)).trans ?_
    | refine (NoEdge.of_new (call_ind_new hx)).trans ?_
    | skip))

set_option hygiene false in
macro "oe_peel" : tactic => `(tactic| (
  rw [bind_eq_ok] at h
  obtain ⟨x, hx, h2⟩ := h
  try simp only [uncurry_eq] at h2
  (try (split at hx <;> (have ehx := Result.ok_injective hx; subst ehx))) <;>
    (oe_step
     have h := h2
     clear h2)))

set_option hygiene false in
macro "oe_leaf" : tactic => `(tactic| (
  have e := ok_snd h
  subst e
  first
    | exact NoEdge.refl _
    | exact .of_new (New.of_len (Ext.resolvedPos _ _ _) rfl)
    | exact .of_new (New.of_len (Ext.resolvedPos _ _ _) rfl)
    | exact .of_new (New.of_len (Ext.excBranches _ _) rfl)))

set_option hygiene false in
macro "oe_auto" : tactic => `(tactic| (
  repeat' (first
    | oe_leaf
    | oe_peel
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

/-! ## The step a call hands back is no `End` -/

/-- The step a call hands back to the walk (`Step kind ws`) is no `End`. -/
abbrev StepNEnd (r : core.result.Result mach_verify.segprod.Op U16) : Prop :=
  ∀ k ws, r = .Ok (.Step k ws) → NotEnd k

set_option hygiene false in
macro "se_step" : tactic => `(tactic| (
  first
    | (have hso := float_un_nEnd hx)
    | (have hso := call_bif_direct_nEnd hx)
    | (have hso := prim_query_call_nEnd hx)
    | (have hso := rt_row_call_nEnd hx)
    | (have hso := apply_mfa_tail_nEnd hx)
    | (have hso := apply_mfa_call_nEnd hx)
    | (rcases call_ind_cases hx with ⟨e0, rfl⟩ | ⟨i0, rfl⟩)
    | skip))

set_option hygiene false in
macro "se_leaf" : tactic => `(tactic| (
  have e := ok_fst h
  subst e
  intro k ws hk
  first
    | (cases hk; done)
    | exact absurd hk (from_residual_ne ‹_› _)
    | exact (‹StepNEnd _›) k ws hk
    | (cases hk; trivial)))

set_option hygiene false in
macro "se_auto" : tactic => `(tactic| (
  repeat' (first
    | se_leaf
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h2⟩ := h
       se_step <;>
         (try simp only [uncurry_eq] at h2
          try simp only at h2
          have h := h2
          clear h2))
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

set_option hygiene false in
macro "se_base" : tactic => `(tactic| (
  repeat' (first
    | se_leaf
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h⟩ := h
       try simp only [uncurry_eq] at h)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

theorem float_un_nEnd {p : Prod'} {ar : XA} {code : U32} {dst src : U8} {s : I64}
    {x : core.result.Result mach_verify.segprod.Op U16 × XA}
    (hx : mach_verify.segprod.float_un p ar code dst src s = ok x) : StepNEnd x.1 := by
  obtain ⟨r, ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.float_un at h
  se_base

set_option maxHeartbeats 1000000 in
theorem call_bif_direct_nEnd {p : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {atoms : Slice String} {ar : XA} {pos : Usize} {s : I64}
    {x : core.result.Result mach_verify.segprod.Op U16 × XA}
    (hx : mach_verify.segprod.call_bif_direct p mf atoms ar pos s = ok x) : StepNEnd x.1 := by
  obtain ⟨r, ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.call_bif_direct at h
  se_base

set_option maxHeartbeats 1000000 in
theorem prim_query_call_nEnd {p : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction} {ar : XA}
    {pos : Usize} {s : I64} {row : mach_verify.linear.table.AdmittedPrim} {key : alloc.vec.Vec U64}
    {n : U32} {bo : Bool} {x : core.result.Result mach_verify.segprod.Op U16 × XA}
    (hx : mach_verify.segprod.prim_query_call p mf ar pos s row key n bo = ok x) : StepNEnd x.1 := by
  obtain ⟨r, ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.prim_query_call at h
  se_base

set_option maxHeartbeats 1000000 in
theorem arith_call_nEnd {p : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction} {ar : XA}
    {pos : Usize} {s : I64} {row : BeamcCore.Verify.mach_verify.linear.table.RtEntry}
    {x : core.result.Result mach_verify.segprod.Op U16 × XA}
    (hx : mach_verify.segprod.arith_call p mf ar pos s row = ok x) : StepNEnd x.1 := by
  obtain ⟨r, ar'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.arith_call at h
  se_base

set_option maxHeartbeats 2000000 in
theorem rt_row_call_nEnd {p : Prod'} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {ar : XA} {pos : Usize} {s : I64} {sym : beamc_core.mach.RtSym}
    {x : core.result.Result mach_verify.segprod.Op U16 × Prod' × XA}
    (hx : mach_verify.segprod.rt_row_call p mf sigs ar pos s sym = ok x) : StepNEnd x.1 := by
  have ne_err : ∀ e : U16, StepNEnd (core.result.Result.Err e) := fun _ _ _ h => by cases h
  unfold mach_verify.segprod.rt_row_call at hx
  obtain ⟨nt, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  obtain ⟨o, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  cases o with
  | none => cases Result.ok_injective hx; exact ne_err _
  | some r =>
  dsimp only at hx
  obtain ⟨na, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  by_cases hbar : r.barrier = 0#u32
  · rw [if_pos hbar] at hx; cases Result.ok_injective hx; exact ne_err _
  rw [if_neg hbar] at hx
  by_cases hsus : r.suspends = true
  · rw [if_pos hsus] at hx
    obtain ⟨b, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    by_cases hb : b = true
    · rw [if_pos hb] at hx; cases Result.ok_injective hx; exact ne_err _
    rw [if_neg hb] at hx
    by_cases hna0 : na = 0#usize
    · rw [if_pos hna0] at hx; cases Result.ok_injective hx; exact ne_err _
    rw [if_neg hna0] at hx
    try dsimp only at hx
    by_cases hlen : na ≥ alloc.vec.Vec.len p.ri.args
    · rw [if_pos hlen] at hx; cases Result.ok_injective hx; exact ne_err _
    rw [if_neg hlen] at hx
    cases hr : r.result with
    | Own | Resolver =>
      rw [hr] at hx; cases Result.ok_injective hx; exact ne_err _
    | Fresh | PrimDispatch =>
      rw [hr] at hx
      repeat' (first
        | (rw [bind_eq_ok] at hx; obtain ⟨_, _, hx⟩ := hx)
        | (split at hx)
        | (simp only [uncurry_eq] at hx))
      all_goals first
        | (simp at hx; done)
        | (cases Result.ok_injective hx
           dsimp only
           first | exact prim_query_call_nEnd ‹_› | exact arith_call_nEnd ‹_›)
        | (cases Result.ok_injective hx
           dsimp only
           exact fun k ws hk => (by first
             | exact absurd hk (from_residual_ne ‹_› _)
             | (cases hk <;> trivial)))
    | Arith =>
      rw [hr] at hx
      obtain ⟨⟨r2, ar1⟩, har, hx⟩ := (bind_eq_ok _ _ _).mp hx
      cases Result.ok_injective hx
      exact arith_call_nEnd har
  · rw [if_neg hsus] at hx
    repeat' (first
      | (rw [bind_eq_ok] at hx; obtain ⟨_, _, hx⟩ := hx)
      | (split at hx)
      | (simp only [uncurry_eq] at hx))
    all_goals first
      | (simp at hx; done)
      | (cases Result.ok_injective hx
         dsimp only
         first | exact prim_query_call_nEnd ‹_› | exact arith_call_nEnd ‹_›)
      | (cases Result.ok_injective hx
         dsimp only
         exact fun k ws hk => (by first
           | exact absurd hk (from_residual_ne ‹_› _)
           | (cases hk <;> trivial)))

/-- **`apply_call`** hands no `End` back. -/
theorem apply_mfa_call_nEnd {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : XA} {pos : Usize} {s : I64} {op : U32} {lead : Usize}
    {x : core.result.Result mach_verify.segprod.Op U16 × mach_verify.segprod.Prod × XA}
    (hx : mach_verify.segprod.apply_call p mf ar pos s op lead = ok x) : StepNEnd x.1 := by
  obtain ⟨r, p', ar'⟩ := x
  rcases apply_mfa_call_cases hx with ⟨⟨e, rfl⟩, -⟩ | ⟨_, _, _, rfl, -⟩
  · exact nofun
  · exact fun k ws hk => by cases hk; exact trivial

set_option maxHeartbeats 3000000 in
/-- **`apply_tail`** (`CallRt ApplyMfa`/`ApplyFun` before a tail jump) pushes no `End Edge`. -/
theorem apply_mfa_tail_noEdge {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {first prev first' prev' : U32} {op : U32} {lead : Usize}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.apply_tail p mf ar pos s first prev op lead = ok (r, p', ar', first', prev')) :
    NoEdge p p' := by
  unfold mach_verify.segprod.apply_tail at h
  oe_auto

set_option maxHeartbeats 3000000 in
/-- **`apply_tail`** (`CallRt ApplyMfa`/`ApplyFun` before a tail jump) hands no step back. -/
theorem apply_mfa_tail_nEnd {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : XA} {pos : Usize} {s : I64} {first prev : U32} {op : U32} {lead : Usize}
    {x : core.result.Result mach_verify.segprod.Op U16 × mach_verify.segprod.Prod × XA × U32 × U32}
    (hx : mach_verify.segprod.apply_tail p mf ar pos s first prev op lead = ok x) : StepNEnd x.1 := by
  obtain ⟨r, p', ar', first', prev'⟩ := x
  have h := hx
  clear hx
  unfold mach_verify.segprod.apply_tail at h
  se_auto

/-! ## Every op but `Label`, `Jmp` and `Jcc` -/

/-- **A call of `op` adds no `End Edge`** and hands back no `End`. -/
def OpEnds (op : beamc_core.mach.MachOp) : Prop :=
  ∀ {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {ar ar' : XA} {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16},
    mach_verify.segprod.one_op p mf sigs atoms ar op pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub') → NoEdge p p' ∧ StepNEnd r

set_option hygiene false in
macro "op_ends" : tactic => `(tactic| (
  unfold OpEnds
  intro p p' mf sigs atoms ar ar' pos start sp sp' onPath onPath' first prev first' prev' sub sub' r h
  unfold mach_verify.segprod.one_op at h
  simp only at h
  constructor
  · oe_auto
  · se_auto))

set_option maxHeartbeats 1000000 in
theorem opEnds_MovRR {x0} {x1} : OpEnds (.MovRR x0 x1) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_MovRI {x0} {x1} : OpEnds (.MovRI x0 x1) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_Load {x0} {x1} {x2} : OpEnds (.Load x0 x1 x2) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_Store {x0} {x1} {x2} : OpEnds (.Store x0 x1 x2) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_Lea {x0} {x1} {x2} : OpEnds (.Lea x0 x1 x2) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_AluRR {x0} {x1} {x2} : OpEnds (.AluRR x0 x1 x2) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_AluRI {x0} {x1} {x2} : OpEnds (.AluRI x0 x1 x2) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_MulOvf {x0} {x1} : OpEnds (.MulOvf x0 x1) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_Shift {x0} {x1} {x2} : OpEnds (.Shift x0 x1 x2) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_CmpRR {x0} {x1} : OpEnds (.CmpRR x0 x1) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_CmpRI {x0} {x1} : OpEnds (.CmpRI x0 x1) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_SetCC {x0} {x1} : OpEnds (.SetCC x0 x1) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_DivRem {x0} : OpEnds (.DivRem x0) := by op_ends

/-- **`packed_export_call`** leaves `p` unchanged and hands no `End` back. -/
private theorem packed_export_call_p_nend {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {atoms : Slice String} {m f n : U32}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.packed_export_call p mf ar pos s atoms m f n = ok (r, p', ar')) :
    p' = p ∧ StepNEnd r := by
  unfold mach_verify.segprod.packed_export_call at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases h1 : i ≥ Slice.len atoms
  · rw [if_pos h1] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e; exact ⟨rfl, nofun⟩
  rw [if_neg h1] at h
  obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases h2 : i2 ≥ Slice.len atoms
  · rw [if_pos h2] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e; exact ⟨rfl, nofun⟩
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
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e; exact ⟨rfl, nofun⟩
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
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e; exact ⟨rfl, nofun⟩
  rw [if_neg harg] at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hb1 : b1 = true
  swap
  · rw [if_neg hb1] at h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e; exact ⟨rfl, nofun⟩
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
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e; exact ⟨rfl, fun k ws hk => by cases hk; exact trivial⟩
  | Break residual =>
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact ⟨rfl, fun k ws hk => absurd hk (from_residual_ne hr1 _)⟩

set_option maxHeartbeats 3000000 in
theorem opEnds_CallFunc {x0} {x1} : OpEnds (.CallFunc x0 x1) := by
  unfold OpEnds
  intro p p' mf sigs atoms ar ar' pos start sp sp' onPath onPath' first prev first' prev' sub sub' r h
  unfold mach_verify.segprod.one_op at h
  simp (config := {maxSteps := 2000000}) only at h
  obtain ⟨t1, ht1, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases e1 : x0 = t1
  · rw [if_pos e1] at h
    constructor
    · oe_auto
    · se_auto
  rw [if_neg e1] at h
  obtain ⟨t2, ht2, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases e2 : x0 = t2
  · rw [if_pos e2] at h
    obtain ⟨a1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨ok1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases ok1 with
    | none =>
      constructor
      · oe_leaf
      · se_leaf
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
          constructor
          · rw [← ok_snd h]; exact NoEdge.of_new (New.of_len (Ext.resolvedPos _ _ _) rfl)
          · se_leaf
        · rw [ite_eq_left rfl] at h
          obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
          cases b2
          · rw [ite_eq_right Bool.false_ne_true] at h
            obtain ⟨x, hx, h⟩ := (bind_eq_ok _ _ _).mp h
            have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
            constructor
            · have hp := (packed_export_call_p_nend (r := x.1) (p' := x.2.1) (ar' := x.2.2) hx).1
              rw [e.2.1.symm.trans hp]
              exact NoEdge.of_new (New.of_len (Ext.resolvedPos _ _ _) rfl)
            · rw [← e.1]
              exact (packed_export_call_p_nend (r := x.1) (p' := x.2.1) (ar' := x.2.2) hx).2
          · rw [ite_eq_left rfl] at h
            obtain ⟨⟨xr, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
            cases xr with
            | Err e =>
              have := Result.ok_injective hcf; subst this
              obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h
              constructor
              · rw [← ok_snd h]; exact NoEdge.of_new (New.of_len (Ext.resolvedPos _ _ _) rfl)
              · se_leaf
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
              constructor
              · rw [← ok_snd h]; exact NoEdge.of_new (New.of_len (Ext.resolvedPos _ _ _) rfl)
              · se_leaf
      · rw [ite_eq_left rfl] at h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases b1
        · rw [ite_eq_right Bool.false_ne_true] at h
          constructor
          · rw [← ok_snd h]; exact NoEdge.of_new (New.of_len (Ext.resolvedPos _ _ _) rfl)
          · se_leaf
        · rw [ite_eq_left rfl] at h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
          have tail_ret_oe : ∀ {p2 p' : mach_verify.segprod.Prod} {r0 : U32} {ar3 : XA}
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
              NoEdge p2 p' ∧ StepNEnd r := by
            intro p2 p' r0 ar3 first1 val1 sub r hr
            obtain ⟨_, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
            obtain ⟨⟨_, _⟩, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
            obtain ⟨_, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
            obtain ⟨⟨r2, p3⟩, hr2, hr⟩ := (bind_eq_ok _ _ _).mp hr
            have e3 : NoEdge p2 p3 := push_end_noEdge hr2 (fun _ _ he => by cases he)
            obtain ⟨cf2, hcf2, hr⟩ := (bind_eq_ok _ _ _).mp hr
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
            cases r2 with
            | Err e =>
              have := Result.ok_injective hcf2; subst this
              obtain ⟨_, hfr, hr⟩ := (bind_eq_ok _ _ _).mp hr
              exact ⟨by rw [← ok_snd hr]; exact e3, by have e := ok_fst hr; subst e; intro k ws hk; exact absurd hk (from_residual_ne hfr _)⟩
            | Ok val2 =>
              have := Result.ok_injective hcf2; subst this
              obtain ⟨⟨p4, first2⟩, hlk2, hr⟩ := (bind_eq_ok _ _ _).mp hr
              exact ⟨by rw [← ok_snd hr]; exact e3.trans (NoEdge.of_new (link_new hlk2)), by have e := ok_fst hr; subst e; intro k ws hk; cases hk⟩
          cases b2
          · rw [ite_eq_right Bool.false_ne_true] at h
            obtain ⟨b3, -, h⟩ := (bind_eq_ok _ _ _).mp h
            cases b3
            · rw [ite_eq_right Bool.false_ne_true] at h
              constructor
              · rw [← ok_snd h]; exact NoEdge.of_new (New.of_len (Ext.resolvedPos _ _ _) rfl)
              · se_leaf
            · rw [ite_eq_left rfl] at h
              obtain ⟨⟨xr, ar3⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
              simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
              cases xr with
              | Err e =>
                have := Result.ok_injective hcf; subst this
                obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h
                constructor
                · rw [← ok_snd h]; exact NoEdge.of_new (New.of_len (Ext.resolvedPos _ _ _) rfl)
                · se_leaf
              | Ok val =>
                have := Result.ok_injective hcf; subst this
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨⟨r1, p1⟩, hp1, h⟩ := (bind_eq_ok _ _ _).mp h
                have e1 : NoEdge p p1 := NoEdge.of_new ((New.of_len (Ext.resolvedPos _ _ _) rfl).trans (push_step_new hp1 trivial))
                obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
                simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
                cases r1 with
                | Err e =>
                  have := Result.ok_injective hcf1; subst this
                  obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h
                  exact ⟨by rw [← ok_snd h]; exact e1, by se_leaf⟩
                | Ok val1 =>
                  have := Result.ok_injective hcf1; subst this
                  obtain ⟨⟨p2, first1⟩, hlk1, h⟩ := (bind_eq_ok _ _ _).mp h
                  have e2 := e1.trans (NoEdge.of_new (link_new hlk1))
                  obtain ⟨mo, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  cases mo with
                  | FrameExit frame =>
                    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                    obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                    obtain ⟨⟨r2, p3⟩, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
                    have e3 := e2.trans (NoEdge.of_new (push_step_new hr2 trivial))
                    obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
                    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
                    cases r2 with
                    | Err e =>
                      have := Result.ok_injective hcf2; subst this
                      obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h
                      exact ⟨by rw [← ok_snd h]; exact e3, by se_leaf⟩
                    | Ok val2 =>
                      have := Result.ok_injective hcf2; subst this
                      obtain ⟨⟨p4, first2⟩, hlk2, h⟩ := (bind_eq_ok _ _ _).mp h
                      obtain ⟨hne, hse⟩ := tail_ret_oe h
                      exact ⟨(e3.trans (NoEdge.of_new (link_new hlk2))).trans hne, hse⟩
                  | _ =>
                    obtain ⟨hne, hse⟩ := tail_ret_oe h
                    exact ⟨e2.trans hne, hse⟩
          · rw [ite_eq_left rfl] at h
            obtain ⟨⟨xr, ar3⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
            cases xr with
            | Err e =>
              have := Result.ok_injective hcf; subst this
              obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h
              constructor
              · rw [← ok_snd h]; exact NoEdge.of_new (New.of_len (Ext.resolvedPos _ _ _) rfl)
              · se_leaf
            | Ok val =>
              have := Result.ok_injective hcf; subst this
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨⟨r1, p1⟩, hp1, h⟩ := (bind_eq_ok _ _ _).mp h
              have e1 : NoEdge p p1 := NoEdge.of_new ((New.of_len (Ext.resolvedPos _ _ _) rfl).trans (push_step_new hp1 trivial))
              obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
              simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
              cases r1 with
              | Err e =>
                have := Result.ok_injective hcf1; subst this
                obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h
                exact ⟨by rw [← ok_snd h]; exact e1, by se_leaf⟩
              | Ok val1 =>
                have := Result.ok_injective hcf1; subst this
                obtain ⟨⟨p2, first1⟩, hlk1, h⟩ := (bind_eq_ok _ _ _).mp h
                have e2 := e1.trans (NoEdge.of_new (link_new hlk1))
                obtain ⟨mo, -, h⟩ := (bind_eq_ok _ _ _).mp h
                cases mo with
                | FrameExit frame =>
                  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  obtain ⟨⟨r2, p3⟩, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
                  have e3 := e2.trans (NoEdge.of_new (push_step_new hr2 trivial))
                  obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
                  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
                  cases r2 with
                  | Err e =>
                    have := Result.ok_injective hcf2; subst this
                    obtain ⟨_, hfr, h⟩ := (bind_eq_ok _ _ _).mp h
                    exact ⟨by rw [← ok_snd h]; exact e3, by se_leaf⟩
                  | Ok val2 =>
                    have := Result.ok_injective hcf2; subst this
                    obtain ⟨⟨p4, first2⟩, hlk2, h⟩ := (bind_eq_ok _ _ _).mp h
                    obtain ⟨hne, hse⟩ := tail_ret_oe h
                    exact ⟨(e3.trans (NoEdge.of_new (link_new hlk2))).trans hne, hse⟩
                | _ =>
                  obtain ⟨hne, hse⟩ := tail_ret_oe h
                  exact ⟨e2.trans hne, hse⟩
  · rw [if_neg e2] at h
    constructor
    · oe_auto
    · se_auto

private theorem bs_call_body_ne {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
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
    StepNEnd r := by
  intro k ws hr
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
    cases e.1.trans hr; trivial
  · simp only [↓reduceIte] at hx
    obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    obtain ⟨o, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    cases o with
    | none =>
      have e := Result.ok_injective hx; simp only [Prod.mk.injEq] at e; cases e.1.trans hr
    | some c =>
      obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨o1, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
      cases o1 with
      | none =>
        have e := Result.ok_injective hx; simp only [Prod.mk.injEq] at e; cases e.1.trans hr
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
        cases e.1.trans hr; trivial

private theorem bs_call_ne {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {op : U32} {collects : Bool}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (hx : mach_verify.segprod.bs_call p mf ar pos s op collects = ok (r, ar')) :
    StepNEnd r := by
  unfold mach_verify.segprod.bs_call at hx
  split at hx
  · split at hx
    · intro k ws hr
      have e := Result.ok_injective hx
      simp only [Prod.mk.injEq] at e
      cases e.1.trans hr
    · exact bs_call_body_ne hx
  · exact bs_call_body_ne hx

set_option maxHeartbeats 3000000 in
theorem opEnds_CallRt {x0} {x1} : OpEnds (.CallRt x0 x1) := by
  cases x0 with
  | BsStartMatch | BsMatch =>
    intro p p' mf sigs atoms ar ar' pos start sp sp' onPath onPath' first prev first' prev' sub sub' r h
    unfold mach_verify.segprod.one_op at h
    obtain ⟨⟨r1, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact ⟨NoEdge.refl _, bs_call_ne h1⟩
  | _ => op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_TailJmpFunc {x0} : OpEnds (.TailJmpFunc x0) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_GrowStack {x0} : OpEnds (.GrowStack x0) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_FrameEnter {x0} : OpEnds (.FrameEnter x0) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_FrameExit {x0} : OpEnds (.FrameExit x0) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_Ret : OpEnds .Ret := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_Trap : OpEnds .Trap := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_LeaSym {x0} {x1} : OpEnds (.LeaSym x0 x1) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_PrimDesc {x0} {x1} : OpEnds (.PrimDesc x0 x1) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_CallInd {x0} {x1} : OpEnds (.CallInd x0 x1) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_TailJmpInd {x0} : OpEnds (.TailJmpInd x0) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_LoadIdx {x0} {x1} {x2} {x3} : OpEnds (.LoadIdx x0 x1 x2 x3) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_Bswap {x0} {x1} : OpEnds (.Bswap x0 x1) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_RorRI {x0} {x1} : OpEnds (.RorRI x0 x1) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_FloatBin {x0} {x1} {x2} {x3} : OpEnds (.FloatBin x0 x1 x2 x3) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_FloatSqrt {x0} {x1} : OpEnds (.FloatSqrt x0 x1) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_FloatNeg {x0} {x1} : OpEnds (.FloatNeg x0 x1) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_IntToFloat {x0} {x1} : OpEnds (.IntToFloat x0 x1) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_FloatToInt {x0} {x1} : OpEnds (.FloatToInt x0 x1) := by op_ends

set_option maxHeartbeats 1000000 in
theorem opEnds_FloatCmp {x0} {x1} : OpEnds (.FloatCmp x0 x1) := by op_ends

/-- **`one_op`'s `End Edge`s are a cut `Label`'s, a `Jmp`'s or a `Jcc`'s.** -/
theorem op_ends {op : beamc_core.mach.MachOp} (nl : ∀ l, op ≠ .Label l) (nj : ∀ l, op ≠ .Jmp l)
    (nc : ∀ cond l, op ≠ .Jcc cond l) : OpEnds op := by
  cases op
  · exact (nl _ rfl).elim
  · exact opEnds_MovRR
  · exact opEnds_MovRI
  · exact opEnds_Load
  · exact opEnds_Store
  · exact opEnds_Lea
  · exact opEnds_AluRR
  · exact opEnds_AluRI
  · exact opEnds_MulOvf
  · exact opEnds_Shift
  · exact opEnds_CmpRR
  · exact opEnds_CmpRI
  · exact opEnds_SetCC
  · exact (nj _ rfl).elim
  · exact (nc _ _ rfl).elim
  · exact opEnds_DivRem
  · exact opEnds_CallFunc
  · exact opEnds_CallRt
  · exact opEnds_TailJmpFunc
  · exact opEnds_GrowStack
  · exact opEnds_FrameEnter
  · exact opEnds_FrameExit
  · exact opEnds_Ret
  · exact opEnds_Trap
  · exact opEnds_LeaSym
  · exact opEnds_PrimDesc
  · exact opEnds_CallInd
  · exact opEnds_TailJmpInd
  · exact opEnds_LoadIdx
  · exact opEnds_Bswap
  · exact opEnds_RorRI
  · exact opEnds_FloatBin
  · exact opEnds_FloatSqrt
  · exact opEnds_FloatNeg
  · exact opEnds_IntToFloat
  · exact opEnds_FloatToInt
  · exact opEnds_FloatCmp

variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
  {p0 : mach_verify.segprod.Prod} {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}

/-- **A produced `End` step is of a `Label`, a `Jmp` or a `Jcc`**, or its entry is no `Edge`. -/
theorem end_ops (I : Inv mf sigs atoms p0 steps ar C) {ends : List (U32 × opt_verify.seg.SegEnd)}
    (en : EndsInv C steps ends) {j : Nat} {a : SymStep} (ha : steps[j]? = some a) (hk : a.kind = .End)
    {c : Call mf sigs atoms} (hc : C j = some c) :
    ((∃ l, c.op = .Label l) ∨ (∃ l, c.op = .Jmp l) ∨ ∃ cond l, c.op = .Jcc cond l) ∨
      ∃ v e, (v, e) ∈ ends ∧ v.val = j ∧ ∀ b ws, e ≠ .Edge b ws := by
  by_cases nl : ∃ l, c.op = .Label l
  · exact .inl (.inl nl)
  by_cases nj : ∃ l, c.op = .Jmp l
  · exact .inl (.inr (.inl nj))
  by_cases nc : ∃ cond l, c.op = .Jcc cond l
  · exact .inl (.inr (.inr nc))
  refine .inr ?_
  obtain ⟨ne, ns⟩ := op_ends (fun l h => nl ⟨l, h⟩) (fun l h => nj ⟨l, h⟩) (fun d l h => nc ⟨d, l, h⟩) c.eq
  obtain ⟨c1, hc1, o, -⟩ := I.get j a ha
  rw [hc] at hc1
  cases hc1
  cases o with
  | @stepped kind ws hr hj same pre =>
    have s := same.1
    rw [hk] at s
    have h1 : kind = .End := kind_of_skel s.symm fun _ _ _ h => by cases h
    subst h1
    exact (show False from ns _ ws hr).elim
  | @inCall lo b hb same pre =>
    have s := same.1
    rw [hk] at s
    obtain ⟨v, e, hm, hv, he⟩ := ne.new j b lo hb (kind_of_skel s.symm fun _ _ _ h => by cases h)
    exact ⟨v, e, (en.calls j c hc).subset hm, hv, he⟩

end BeamcProofs.CertCheck.SegprodTrace
