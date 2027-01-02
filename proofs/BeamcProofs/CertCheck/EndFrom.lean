import BeamcProofs.CertCheck.OpEnds

/-!
# Which op a segment's end comes from (CUT-P-ENDS; LV)

Beside the edges (`OpEnds`), the producer pushes a `Return` at a `Ret` and at a call of the packed resolver it reads as
a tail one, a `TailCall` of `f` at a `TailJmpFunc f`, `Unreachable` at a `Trap` and a `Raise` at a `CallRt Raise`
(`EndFrom`), and no other call pushes an `End` (`op_from`). So the op of the walk's current call is read off the
segment's end there (`end_from`): `RouteB/Checker/EndKind.lean` reads it off the step kinds `StepW` splits on.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

/-- **The end the producer pushes at op `op`**, where it is no edge. -/
abbrev EndFrom (op : beamc_core.mach.MachOp) (e : opt_verify.seg.SegEnd) : Prop :=
  match op with
  | .Ret => ∃ vs, e = .Return vs
  | .CallFunc _ _ => ∃ vs, e = .Return vs
  | .TailJmpFunc f => ∃ imm args, e = .TailCall (.Direct f) imm args
  | .Trap => e = .Unreachable
  | .CallRt s _ => (s = .Raise ∧ ∃ c r, e = .Raise c r) ∨
      ((s = .ApplyMfa ∨ s = .ApplyFun) ∧ ∃ vs, e = .Return vs)
  | _ => False

/-- **Every `End` a producer call adds comes with an entry of the sort `Q`.** -/
structure NewEnds (Q : opt_verify.seg.SegEnd → Prop) (p p' : mach_verify.segprod.Prod) : Prop where
  ext : Ext p p'
  new : ∀ j b, p.steps.val.length ≤ j → p'.steps.val[j]? = some b → b.kind = .End →
    ∃ v e, (v, e) ∈ p'.ends.val ∧ v.val = j ∧ Q e

section NewEnds
variable {Q : opt_verify.seg.SegEnd → Prop}

theorem NewEnds.of_new {p p' : mach_verify.segprod.Prod} (h : New NotEnd p p') : NewEnds Q p p' := by
  refine ⟨h.ext, fun j b hj hb hk => ?_⟩
  have q := (h.new j b hj hb).2
  rw [hk] at q
  exact (show False from q).elim

theorem NewEnds.refl (p : mach_verify.segprod.Prod) : NewEnds Q p p := .of_new (.refl p)

theorem NewEnds.trans {p1 p2 p3 : mach_verify.segprod.Prod} (h1 : NewEnds Q p1 p2) (h2 : NewEnds Q p2 p3) :
    NewEnds Q p1 p3 := by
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

theorem push_end_newEnds {p p' : mach_verify.segprod.Prod} {e : opt_verify.seg.SegEnd}
    {r : core.result.Result U32 U16} (h : mach_verify.segprod.push_end p e = ok (r, p')) (he : Q e) :
    NewEnds Q p p' := by
  rcases push_end_ok h with ⟨-, rfl⟩ | ⟨i, -, hi, hs, -, hn⟩
  · exact .refl _
  · refine ⟨push_end_ext h, fun j b hj hb _ => ⟨i, e, by rw [hn]; simp, ?_, he⟩⟩
    have hlt := (List.getElem?_eq_some_iff.mp hb).1
    rw [hs] at hlt
    simp only [List.length_append, List.length_singleton] at hlt
    omega

end NewEnds

theorem push_rt_clobbers_newEnds {Q : opt_verify.seg.SegEnd → Prop} {p p' : mach_verify.segprod.Prod}
    {first prev first' prev' : U32}
    {keep : Slice U32} {r : core.result.Result Unit U16}
    (h : mach_verify.segprod.push_rt_clobbers p first prev keep = ok (r, p', first', prev')) : NewEnds Q p p' := by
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

/-! ## `eo_auto`: `OpEnds`' `oe_auto` for `NewEnds` -/

set_option hygiene false in
macro "eo_step" : tactic => `(tactic| (
  first
    | refine (NewEnds.of_new (push_step_new hx trivial)).trans ?_
    | refine (push_end_newEnds hx (by
        first | exact ⟨_, rfl⟩ | exact ⟨_, _, rfl⟩ | exact .inl ⟨rfl, _, _, rfl⟩
              | exact .inr ⟨.inl rfl, _, rfl⟩ | exact .inr ⟨.inr rfl, _, rfl⟩ | rfl)).trans ?_
    | refine (NewEnds.of_new (link_new hx)).trans ?_
    | refine (push_rt_clobbers_newEnds hx).trans ?_
    | refine (NewEnds.of_new (excb_new hx)).trans ?_
    | refine (NewEnds.of_new ((New.of_len (Ext.resolved _ _) rfl).trans (push_step_new hx trivial))).trans ?_
    | refine (NewEnds.of_new ((New.of_len (Ext.resolvedPos _ _ _) rfl).trans (push_step_new hx trivial))).trans ?_
    | refine (NewEnds.of_new (rt_row_call_new hx)).trans ?_
    | refine (NewEnds.of_new (call_ind_new hx)).trans ?_
    | skip))

set_option hygiene false in
macro "eo_peel" : tactic => `(tactic| (
  rw [bind_eq_ok] at h
  obtain ⟨x, hx, h2⟩ := h
  try simp only [uncurry_eq] at h2
  (try (split at hx <;> (have ehx := Result.ok_injective hx; subst ehx))) <;>
    (eo_step
     have h := h2
     clear h2)))

set_option hygiene false in
macro "eo_leaf" : tactic => `(tactic| (
  have e := ok_snd h
  subst e
  first
    | exact NewEnds.refl _
    | exact .of_new (New.of_len (Ext.resolved _ _) rfl)
    | exact .of_new (New.of_len (Ext.resolvedPos _ _ _) rfl)
    | exact .of_new (New.of_len (Ext.excBranches _ _) rfl)))

set_option hygiene false in
macro "eo_auto" : tactic => `(tactic| (
  repeat' (first
    | eo_leaf
    | eo_peel
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

/-! ## Every op but `Label`, `Jmp` and `Jcc` -/

/-- **A call of `op` adds no `End` but those of `EndFrom op`.** -/
def OpFrom (op : beamc_core.mach.MachOp) : Prop :=
  ∀ {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {ar ar' : XA} {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16},
    mach_verify.segprod.one_op p mf sigs atoms ar op pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub') → NewEnds (EndFrom op) p p'

set_option hygiene false in
macro "op_from" : tactic => `(tactic| (
  unfold OpFrom
  intro p p' mf sigs atoms ar ar' pos start sp sp' onPath onPath' first prev first' prev' sub sub' r h
  unfold mach_verify.segprod.one_op at h
  simp only at h
  eo_auto))

set_option maxHeartbeats 1000000 in
theorem opFrom_MovRR {x0} {x1} : OpFrom (.MovRR x0 x1) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_MovRI {x0} {x1} : OpFrom (.MovRI x0 x1) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_Load {x0} {x1} {x2} : OpFrom (.Load x0 x1 x2) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_Store {x0} {x1} {x2} : OpFrom (.Store x0 x1 x2) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_Lea {x0} {x1} {x2} : OpFrom (.Lea x0 x1 x2) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_AluRR {x0} {x1} {x2} : OpFrom (.AluRR x0 x1 x2) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_AluRI {x0} {x1} {x2} : OpFrom (.AluRI x0 x1 x2) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_MulOvf {x0} {x1} : OpFrom (.MulOvf x0 x1) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_Shift {x0} {x1} {x2} : OpFrom (.Shift x0 x1 x2) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_CmpRR {x0} {x1} : OpFrom (.CmpRR x0 x1) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_CmpRI {x0} {x1} : OpFrom (.CmpRI x0 x1) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_SetCC {x0} {x1} : OpFrom (.SetCC x0 x1) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_DivRem {x0} : OpFrom (.DivRem x0) := by op_from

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
theorem opFrom_CallFunc {x0} {x1} : OpFrom (.CallFunc x0 x1) := by
  unfold OpFrom
  intro p p' mf sigs atoms ar ar' pos start sp sp' onPath onPath' first prev first' prev' sub sub' r h
  unfold mach_verify.segprod.one_op at h
  simp (config := {maxSteps := 2000000}) only at h
  obtain ⟨t1, ht1, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases e1 : x0 = t1
  · rw [ite_eq_left e1] at h
    eo_auto
  rw [ite_eq_right e1] at h
  obtain ⟨t2, ht2, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases e2 : x0 = t2
  · rw [ite_eq_left e2] at h
    obtain ⟨a1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨ok1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases ok1 with
    | none => rw [← ok_snd h]; exact .refl _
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
          rw [← ok_snd h]; exact NewEnds.of_new (New.of_len (Ext.resolvedPos _ _ _) rfl)
        · rw [ite_eq_left rfl] at h
          obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
          cases b2
          · rw [ite_eq_right Bool.false_ne_true] at h
            obtain ⟨x, hx, h⟩ := (bind_eq_ok _ _ _).mp h
            have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
            have hp := packed_export_call_p (r := x.1) (p' := x.2.1) (ar' := x.2.2) hx
            rw [e.2.1.symm.trans hp]
            exact NewEnds.of_new (New.of_len (Ext.resolvedPos _ _ _) rfl)
          · rw [ite_eq_left rfl] at h
            obtain ⟨⟨xr, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
            cases xr with
            | Err e =>
              have := Result.ok_injective hcf; subst this
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              rw [← ok_snd h]; exact NewEnds.of_new (New.of_len (Ext.resolvedPos _ _ _) rfl)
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
              rw [← ok_snd h]; exact NewEnds.of_new (New.of_len (Ext.resolvedPos _ _ _) rfl)
      · rw [ite_eq_left rfl] at h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases b1
        · rw [ite_eq_right Bool.false_ne_true] at h
          rw [← ok_snd h]; exact NewEnds.of_new (New.of_len (Ext.resolvedPos _ _ _) rfl)
        · rw [ite_eq_left rfl] at h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
          have tail_ret_ef : ∀ {p2 p' : mach_verify.segprod.Prod} {r0 : U32} {ar3 : XA}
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
              NewEnds (EndFrom (.CallFunc x0 x1)) p2 p' := by
            intro p2 p' r0 ar3 first1 val1 sub r hr
            obtain ⟨_, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
            obtain ⟨⟨_, _⟩, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
            obtain ⟨v2, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
            obtain ⟨⟨r2, p3⟩, hr2, hr⟩ := (bind_eq_ok _ _ _).mp hr
            have e3 : NewEnds (EndFrom (.CallFunc x0 x1)) p2 p3 := push_end_newEnds hr2 ⟨v2, rfl⟩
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
              rw [← ok_snd hr]; exact e3.trans (NewEnds.of_new (link_new hlk2))
          cases b2
          · rw [ite_eq_right Bool.false_ne_true] at h
            obtain ⟨b3, -, h⟩ := (bind_eq_ok _ _ _).mp h
            cases b3
            · rw [ite_eq_right Bool.false_ne_true] at h
              rw [← ok_snd h]; exact NewEnds.of_new (New.of_len (Ext.resolvedPos _ _ _) rfl)
            · rw [ite_eq_left rfl] at h
              obtain ⟨⟨xr, ar3⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
              simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
              cases xr with
              | Err e =>
                have := Result.ok_injective hcf; subst this
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                rw [← ok_snd h]; exact NewEnds.of_new (New.of_len (Ext.resolvedPos _ _ _) rfl)
              | Ok val =>
                have := Result.ok_injective hcf; subst this
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨⟨r1, p1⟩, hp1, h⟩ := (bind_eq_ok _ _ _).mp h
                have e1 : NewEnds (EndFrom (.CallFunc x0 x1)) p p1 :=
                  NewEnds.of_new ((New.of_len (Ext.resolvedPos _ _ _) rfl).trans (push_step_new hp1 trivial))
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
                  have e2 := e1.trans (NewEnds.of_new (link_new hlk1))
                  obtain ⟨mo, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  cases mo with
                  | FrameExit frame =>
                    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                    obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                    obtain ⟨⟨r2, p3⟩, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
                    have e3 := e2.trans (NewEnds.of_new (push_step_new hr2 trivial))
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
                      exact (e3.trans (NewEnds.of_new (link_new hlk2))).trans (tail_ret_ef h)
                  | _ => exact e2.trans (tail_ret_ef h)
          · rw [ite_eq_left rfl] at h
            obtain ⟨⟨xr, ar3⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
            cases xr with
            | Err e =>
              have := Result.ok_injective hcf; subst this
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              rw [← ok_snd h]; exact NewEnds.of_new (New.of_len (Ext.resolvedPos _ _ _) rfl)
            | Ok val =>
              have := Result.ok_injective hcf; subst this
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨⟨r1, p1⟩, hp1, h⟩ := (bind_eq_ok _ _ _).mp h
              have e1 : NewEnds (EndFrom (.CallFunc x0 x1)) p p1 :=
                NewEnds.of_new ((New.of_len (Ext.resolvedPos _ _ _) rfl).trans (push_step_new hp1 trivial))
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
                have e2 := e1.trans (NewEnds.of_new (link_new hlk1))
                obtain ⟨mo, -, h⟩ := (bind_eq_ok _ _ _).mp h
                cases mo with
                | FrameExit frame =>
                  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  obtain ⟨⟨r2, p3⟩, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
                  have e3 := e2.trans (NewEnds.of_new (push_step_new hr2 trivial))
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
                    exact (e3.trans (NewEnds.of_new (link_new hlk2))).trans (tail_ret_ef h)
                | _ => exact e2.trans (tail_ret_ef h)
  · rw [ite_eq_right e2] at h
    eo_auto

set_option maxHeartbeats 3000000 in
/-- **`apply_tail`** (`CallRt ApplyMfa`/`ApplyFun` before a tail jump) adds the `Return` of the answer's register alone. -/
theorem apply_mfa_tail_newEnds {sym : beamc_core.mach.RtSym} {k : U32}
    (hsym : sym = .ApplyMfa ∨ sym = .ApplyFun)
    {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {first prev first' prev' : U32} {op : U32} {lead : Usize}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.apply_tail p mf ar pos s first prev op lead = ok (r, p', ar', first', prev')) : NewEnds
    (EndFrom (.CallRt sym k)) p p' := by
  unfold mach_verify.segprod.apply_tail at h
  rcases hsym with rfl | rfl <;> eo_auto

theorem apply_handler_call_new_end {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {op : U32} {lead : Usize}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.apply_handler_call p mf ar pos s op lead = ok (r, p', ar')) :
    New NotEnd p p' := by
  rcases apply_handler_call_cases h with ⟨-, rfl⟩ | ⟨_, _, _, _, -, rfl⟩
  · exact .refl _
  · refine ⟨⟨Mono.refl _, ⟨rfl, rfl, rfl, rfl⟩, .same rfl⟩, fun j b hj hb => ?_⟩
    have := (List.getElem?_eq_some_iff.mp hb).1
    dsimp only at this
    omega

set_option maxHeartbeats 3000000 in
theorem opFrom_CallRt {x0} {x1} : OpFrom (.CallRt x0 x1) := by
  cases x0 with
  | ApplyMfa =>
    intro p p' mf sigs atoms ar ar' pos start sp sp' onPath onPath' first prev first' prev' sub sub' r h
    exact (one_op_applyMfa h).1.elim
      (fun h => apply_mfa_tail_newEnds (.inl rfl) h.2.2)
      (fun h => h.elim (fun h => .of_new (apply_handler_call_new_end h.2.2.1)) fun h => .of_new (apply_mfa_call_new h.2.1))
  | ApplyFun =>
    intro p p' mf sigs atoms ar ar' pos start sp sp' onPath onPath' first prev first' prev' sub sub' r h
    exact (one_op_applyFun h).1.elim (fun h => apply_mfa_tail_newEnds (.inr rfl) h.2) fun h => .of_new (apply_mfa_call_new h.2.1)
  | _ => op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_TailJmpFunc {x0} : OpFrom (.TailJmpFunc x0) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_GrowStack {x0} : OpFrom (.GrowStack x0) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_FrameEnter {x0} : OpFrom (.FrameEnter x0) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_FrameExit {x0} : OpFrom (.FrameExit x0) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_Ret : OpFrom .Ret := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_Trap : OpFrom .Trap := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_LeaSym {x0} {x1} : OpFrom (.LeaSym x0 x1) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_PrimDesc {x0} {x1} : OpFrom (.PrimDesc x0 x1) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_CallInd {x0} {x1} : OpFrom (.CallInd x0 x1) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_TailJmpInd {x0} : OpFrom (.TailJmpInd x0) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_LoadIdx {x0} {x1} {x2} {x3} : OpFrom (.LoadIdx x0 x1 x2 x3) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_Bswap {x0} {x1} : OpFrom (.Bswap x0 x1) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_RorRI {x0} {x1} : OpFrom (.RorRI x0 x1) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_FloatBin {x0} {x1} {x2} {x3} : OpFrom (.FloatBin x0 x1 x2 x3) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_FloatSqrt {x0} {x1} : OpFrom (.FloatSqrt x0 x1) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_FloatNeg {x0} {x1} : OpFrom (.FloatNeg x0 x1) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_IntToFloat {x0} {x1} : OpFrom (.IntToFloat x0 x1) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_FloatToInt {x0} {x1} : OpFrom (.FloatToInt x0 x1) := by op_from

set_option maxHeartbeats 1000000 in
theorem opFrom_FloatCmp {x0} {x1} : OpFrom (.FloatCmp x0 x1) := by op_from

theorem op_from {op : beamc_core.mach.MachOp} (nl : ∀ l, op ≠ .Label l) (nj : ∀ l, op ≠ .Jmp l)
    (nc : ∀ cond l, op ≠ .Jcc cond l) : OpFrom op := by
  cases op
  · exact (nl _ rfl).elim
  · exact opFrom_MovRR
  · exact opFrom_MovRI
  · exact opFrom_Load
  · exact opFrom_Store
  · exact opFrom_Lea
  · exact opFrom_AluRR
  · exact opFrom_AluRI
  · exact opFrom_MulOvf
  · exact opFrom_Shift
  · exact opFrom_CmpRR
  · exact opFrom_CmpRI
  · exact opFrom_SetCC
  · exact (nj _ rfl).elim
  · exact (nc _ _ rfl).elim
  · exact opFrom_DivRem
  · exact opFrom_CallFunc
  · exact opFrom_CallRt
  · exact opFrom_TailJmpFunc
  · exact opFrom_GrowStack
  · exact opFrom_FrameEnter
  · exact opFrom_FrameExit
  · exact opFrom_Ret
  · exact opFrom_Trap
  · exact opFrom_LeaSym
  · exact opFrom_PrimDesc
  · exact opFrom_CallInd
  · exact opFrom_TailJmpInd
  · exact opFrom_LoadIdx
  · exact opFrom_Bswap
  · exact opFrom_RorRI
  · exact opFrom_FloatBin
  · exact opFrom_FloatSqrt
  · exact opFrom_FloatNeg
  · exact opFrom_IntToFloat
  · exact opFrom_FloatToInt
  · exact opFrom_FloatCmp

variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
  {p0 : mach_verify.segprod.Prod} {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}

/-- **A produced `End` step of an op that makes no edge has the entry of that op's sort.** -/
theorem end_from (I : Inv mf sigs atoms p0 steps ar C) {ends : List (U32 × opt_verify.seg.SegEnd)}
    (en : EndsInv C steps ends) {j : Nat} {a : SymStep} (ha : steps[j]? = some a) (hk : a.kind = .End)
    {c : Call mf sigs atoms} (hc : C j = some c) (nl : ∀ l, c.op ≠ .Label l) (nj : ∀ l, c.op ≠ .Jmp l)
    (nc : ∀ cond l, c.op ≠ .Jcc cond l) : ∃ v e, (v, e) ∈ ends ∧ v.val = j ∧ EndFrom c.op e := by
  have ne := op_from nl nj nc c.eq
  have ns := (op_ends nl nj nc c.eq).2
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
