import BeamcProofs.CertCheck.SegprodClobbers
import BeamcProofs.CertCheck.RegRoles

/-! # BAR-NC-KEEP, part A at `call_clobbers` (P4)

`call_clobbers p ar rets` writes every return register of `rets`, then `push_caller_saved_none`
with `keep := rets` (`Covers`), then the flags. So a role register of the producer (`RoleOf`)
that the barrier step's writes do not name is a callee-saved GPR (`CsrX86`), `sp` or `ctx`
(`unwritten_kept`): `keepW_of`'s part A with `Keep := CsrX86`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.BarNcKeep

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.CertCheck.SubstMemo (vec_push_ok)
open BeamcProofs.CertCheck.SegprodClobbers

/-- Every register of `rets` is named by a write of `ws`. -/
def RetsIn (rets : List U32) (ws : List opt_verify.seg.Write) : Prop :=
  ∀ r ∈ rets, ∃ w ∈ ws, w.loc = .Reg r

theorem ccLoop {rets : Slice U32} {ph : U32} {ws0 ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.call_clobbers_loop rets ws0 ph 0#usize = ok ws) :
    RetsIn rets.val ws.val := by
  unfold mach_verify.segprod.call_clobbers_loop at h
  refine loop_success
    (fun (y : alloc.vec.Vec opt_verify.seg.Write × Usize) =>
      mach_verify.segprod.call_clobbers_loop.body rets ph y.1 y.2)
    (fun y => ∀ k r, k < y.2.val → rets.val[k]? = some r → ∃ w ∈ y.1.val, w.loc = .Reg r)
    (fun ws => RetsIn rets.val ws.val)
    ?_ ?_ (ws0, 0#usize) ws ?_ h
  · rintro ⟨v, i⟩ y' hy hb
    unfold mach_verify.segprod.call_clobbers_loop.body at hb
    by_cases hc : i < Slice.len rets
    · rw [if_pos hc] at hb
      obtain ⟨x, hx, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨v1, hv1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨i3, hi3, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq] at e
      subst e
      have ev := vec_push_ok hv1
      have gx := BeamcProofs.CertCheck.RegRoles.sget hx
      have hi := BeamcProofs.CertCheck.RegRoles.add1 hi3
      intro k r hk hkr
      simp only at hk
      rw [ev]
      rcases Nat.lt_succ_iff_lt_or_eq.mp (hi ▸ hk) with hlt | heq
      · obtain ⟨w, hw, hl⟩ := hy k r hlt hkr
        exact ⟨w, List.mem_append_left _ hw, hl⟩
      · subst heq
        rw [gx] at hkr
        cases hkr
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
    · rw [if_neg hc] at hb
      cases Result.ok_injective hb
  · rintro ⟨v, i⟩ b hy hb
    unfold mach_verify.segprod.call_clobbers_loop.body at hb
    by_cases hc : i < Slice.len rets
    · rw [if_pos hc] at hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · rw [if_neg hc] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      have hge : rets.val.length ≤ i.val := by
        have : ¬ i.val < (Slice.len rets).val := hc
        simp only [Slice.len_val, Slice.length] at this
        omega
      intro r hr
      obtain ⟨k, hk⟩ := mem_idx hr
      have hkl := (List.getElem?_eq_some_iff.mp hk).1
      exact hy k r (show k < i.val by omega) hk
  · intro k r hk
    simp at hk

/-- **`call_clobbers`' writes**: every return register, and `Covers` with `keep := rets`. -/
theorem callClobbers_covers {p : mach_verify.segprod.Prod} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {rets : Slice U32} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.call_clobbers p ar rets = ok (ws, ar')) :
    RetsIn rets.val ws.val ∧ Covers p rets.val false ws.val := by
  unfold mach_verify.segprod.call_clobbers at h
  obtain ⟨⟨ph, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨ws1, hws1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws2, hws2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨w, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws3, hws3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨e1, -⟩ := Prod.mk.inj (Result.ok_injective h)
  subst e1
  have r1 := ccLoop hws1
  obtain ⟨p2, c2⟩ := push_caller_saved_none_covers hws2
  have p3 : ws2.val <+: ws3.val := by rw [vec_push_ok hws3]; exact List.prefix_append _ _
  have p13 := p2.trans p3
  exact ⟨fun r hr => by
      obtain ⟨w, hw, hl⟩ := r1 r hr
      exact ⟨w, p13.subset hw, hl⟩,
    c2.mono p3⟩

/-- What `segprod::reg_roles` lists of the producer's register conventions: neither `sp` nor `ctx` (#2071). -/
def Listed (ri : mach_verify.segprod.Regs) (r : U32) : Prop :=
  (∃ x ∈ ri.pool.val, r = UScalar.cast .U32 x) ∨ (∃ x ∈ ri.falloc.val, r = UScalar.cast .U32 x) ∨
  r = UScalar.cast .U32 ri.s0 ∨ r = UScalar.cast .U32 ri.s1 ∨
  r = UScalar.cast .U32 ri.fs0 ∨ r = UScalar.cast .U32 ri.fs1 ∨
  r = UScalar.cast .U32 ri.heap ∨ r = UScalar.cast .U32 ri.reds

/-- A role register of the producer's register conventions (`segprod::is_role_reg`,
`segprod::reg_roles`), or `sp` / `ctx` (which `reg_roles` does not list, #2071). -/
def RoleOf (ri : mach_verify.segprod.Regs) (r : U32) : Prop :=
  (∃ x ∈ ri.pool.val, r = UScalar.cast .U32 x) ∨ (∃ x ∈ ri.falloc.val, r = UScalar.cast .U32 x) ∨
  r = UScalar.cast .U32 ri.s0 ∨ r = UScalar.cast .U32 ri.s1 ∨
  r = UScalar.cast .U32 ri.fs0 ∨ r = UScalar.cast .U32 ri.fs1 ∨
  r = UScalar.cast .U32 ri.heap ∨ r = UScalar.cast .U32 ri.reds ∨
  r = UScalar.cast .U32 ri.sp ∨ r = UScalar.cast .U32 ri.ctx

/-- **Part A**: a role register that no write of a `call_clobbers` step names is callee-saved,
`sp` or `ctx`. -/
theorem unwritten_kept {p : mach_verify.segprod.Prod} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {rets : Slice U32} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.call_clobbers p ar rets = ok (ws, ar')) {r : U32}
    (hrole : RoleOf p.ri r) (hnw : ∀ w ∈ ws.val, w.loc ≠ .Reg r) :
    CsrX86 r ∨ r = UScalar.cast .U32 p.ri.sp ∨ r = UScalar.cast .U32 p.ri.ctx := by
  obtain ⟨hR, hC⟩ := callClobbers_covers h
  have no : ∀ q, Cov rets.val ws.val q → q ≠ r := by
    rintro q (hq | ⟨w, hw, hl⟩) rfl
    · obtain ⟨w, hw, hl⟩ := hR q hq
      exact hnw w hw hl
    · exact hnw w hw hl
  rcases hrole with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases hcs : CsrX86 (UScalar.cast .U32 x)
    · exact .inl hcs
    · exact absurd rfl (no _ (hC.pool x hx hcs))
  · exact absurd rfl (no _ (hC.falloc x hx))
  · exact absurd rfl (no _ hC.s0)
  · exact absurd rfl (no _ hC.s1)
  · exact absurd rfl (no _ hC.fs0)
  · exact absurd rfl (no _ hC.fs1)
  · exact absurd rfl (no _ (hC.heap rfl))
  · exact absurd rfl (no _ (hC.reds rfl))
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

/-! ### The checker's `reg_roles` are the producer's role registers -/

theorem toVec8 {s : Slice U8} {v : alloc.vec.Vec U8}
    (h : alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok v) : v.val = s.val := by
  have spec := alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (fun _ _ => rfl)
  rw [h] at spec
  exact (congrArg Slice.val ((Aeneas.Std.WP.spec_ok v).mp spec)).symm

theorem lift_eq {α} {x y : α} (h : lift x = ok y) : y = x := (Result.ok_injective h).symm

theorem rrLoop0 {src : Slice U8} {out0 out : alloc.vec.Vec U32} {n j : Usize}
    (h : mach_verify.segprod.reg_roles_loop0 src out0 n j = ok out) :
    ∀ x ∈ out.val, x ∈ out0.val ∨ ∃ y ∈ src.val, x = UScalar.cast .U32 y := by
  unfold mach_verify.segprod.reg_roles_loop0 at h
  refine loop_success
    (fun (y : alloc.vec.Vec U32 × Usize) => mach_verify.segprod.reg_roles_loop0.body src n y.1 y.2)
    (fun y => ∀ x ∈ y.1.val, x ∈ out0.val ∨ ∃ z ∈ src.val, x = UScalar.cast .U32 z)
    (fun o => ∀ x ∈ o.val, x ∈ out0.val ∨ ∃ z ∈ src.val, x = UScalar.cast .U32 z)
    ?_ ?_ (out0, j) out (fun x hx => .inl hx) h
  · rintro ⟨o, k⟩ y' hy hb
    unfold mach_verify.segprod.reg_roles_loop0.body at hb
    by_cases hc : k < n
    · rw [if_pos hc] at hb
      obtain ⟨i, hi, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨i1, hi1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨o1, ho1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨k1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq] at e
      subst e
      intro x hx
      rw [vec_push_ok ho1] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hy x hx
      · rw [List.mem_singleton] at hx
        subst hx
        obtain ⟨hlt, rfl⟩ := BeamcProofs.CertCheck.RegRoles.sidx hi
        exact .inr ⟨_, List.getElem_mem hlt, lift_eq hi1⟩
    · rw [if_neg hc] at hb
      cases Result.ok_injective hb
  · rintro ⟨o, k⟩ b hy hb
    unfold mach_verify.segprod.reg_roles_loop0.body at hb
    by_cases hc : k < n
    · rw [if_pos hc] at hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · rw [if_neg hc] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact hy

theorem rr_loop1_eq :
    mach_verify.segprod.reg_roles_loop1 = mach_verify.segprod.reg_roles_loop0 := by
  funext src o n j
  unfold mach_verify.segprod.reg_roles_loop1 mach_verify.segprod.reg_roles_loop0
    mach_verify.segprod.reg_roles_loop1.body mach_verify.segprod.reg_roles_loop0.body
  rfl

/-- **What `segprod::reg_roles` lists** (`Listed`) of `regs_of (reg_info target)`. -/
theorem regRoles_listed {target : BeamcCore.Opt.Target} {ri : beamc_core.mach.RegInfo}
    {rg : mach_verify.segprod.Regs} {v : alloc.vec.Vec U32}
    (hri : BeamcCore.CertCheck.mach.reg_info target = ok ri)
    (hrg : mach_verify.segprod.regs_of ri = ok rg)
    (hv : mach_verify.segprod.reg_roles target = ok v) :
    ∀ r ∈ v.val, Listed rg r := by
  unfold mach_verify.segprod.regs_of at hrg
  obtain ⟨v0, h0, hrg⟩ := (bind_eq_ok _ _ _).mp hrg
  obtain ⟨v1, h1, hrg⟩ := (bind_eq_ok _ _ _).mp hrg
  obtain ⟨v2, -, hrg⟩ := (bind_eq_ok _ _ _).mp hrg
  obtain ⟨v3, -, hrg⟩ := (bind_eq_ok _ _ _).mp hrg
  have erg := (Result.ok_injective hrg).symm
  subst erg
  have e0 := toVec8 h0
  have e1 := toVec8 h1
  unfold mach_verify.segprod.reg_roles at hv
  obtain ⟨ri', hri', hv⟩ := (bind_eq_ok _ _ _).mp hv
  rw [hri] at hri'
  cases Result.ok_injective hri'
  obtain ⟨o0, ho0, hv⟩ := (bind_eq_ok _ _ _).mp hv
  obtain ⟨o1, ho1, hv⟩ := (bind_eq_ok _ _ _).mp hv
  rw [rr_loop1_eq] at ho1
  have g0 := rrLoop0 ho0
  have g1 := rrLoop0 ho1
  obtain ⟨a0, ha0, hv⟩ := (bind_eq_ok _ _ _).mp hv
  obtain ⟨o2, ho2, hv⟩ := (bind_eq_ok _ _ _).mp hv
  obtain ⟨a1, ha1, hv⟩ := (bind_eq_ok _ _ _).mp hv
  obtain ⟨o3, ho3, hv⟩ := (bind_eq_ok _ _ _).mp hv
  obtain ⟨a2, ha2, hv⟩ := (bind_eq_ok _ _ _).mp hv
  obtain ⟨o4, ho4, hv⟩ := (bind_eq_ok _ _ _).mp hv
  obtain ⟨a3, ha3, hv⟩ := (bind_eq_ok _ _ _).mp hv
  obtain ⟨o5, ho5, hv⟩ := (bind_eq_ok _ _ _).mp hv
  obtain ⟨a4, ha4, hv⟩ := (bind_eq_ok _ _ _).mp hv
  obtain ⟨o6, ho6, hv⟩ := (bind_eq_ok _ _ _).mp hv
  obtain ⟨a5, ha5, hv⟩ := (bind_eq_ok _ _ _).mp hv
  rw [lift_eq ha0] at ho2; rw [lift_eq ha1] at ho3; rw [lift_eq ha2] at ho4
  rw [lift_eq ha3] at ho5; rw [lift_eq ha4] at ho6; rw [lift_eq ha5] at hv
  rw [vec_push_ok hv, vec_push_ok ho6, vec_push_ok ho5,
    vec_push_ok ho4, vec_push_ok ho3, vec_push_ok ho2]
  intro r hr
  simp only [List.mem_append, List.mem_singleton, List.append_assoc] at hr
  unfold Listed
  simp only [e0, e1]
  rcases hr with hr | hr | hr | hr | hr | hr | hr
  · rcases g1 r hr with hr | ⟨y, hy, rfl⟩
    · rcases g0 r hr with hr | ⟨y, hy, rfl⟩
      · simp at hr
      · exact .inl ⟨y, hy, rfl⟩
    · exact .inr (.inl ⟨y, hy, rfl⟩)
  all_goals (subst hr; simp)

/-- **`segprod::reg_roles` lists role registers** of `regs_of (reg_info target)`. -/
theorem regRoles_role {target : BeamcCore.Opt.Target} {ri : beamc_core.mach.RegInfo}
    {rg : mach_verify.segprod.Regs} {v : alloc.vec.Vec U32}
    (hri : BeamcCore.CertCheck.mach.reg_info target = ok ri)
    (hrg : mach_verify.segprod.regs_of ri = ok rg)
    (hv : mach_verify.segprod.reg_roles target = ok v) :
    ∀ r ∈ v.val, RoleOf rg r := by
  intro r hr
  have h := regRoles_listed hri hrg hv r hr
  unfold Listed at h
  unfold RoleOf
  rcases h with h | h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]

/-! ### `keepW` at a `call_clobbers` barrier -/

/-- **BAR-NC-KEEP at a `call_clobbers` barrier step** (T7 / T8 / T9's `call_clobbers rets`, E2
`Barrier.lean`): a register that holds a node (`Holds`, `RegHolds` of the walk state) is in the
checker's `reg_roles` (part C, `RegsIn.regsIn_run` with `RegRoles.checkMach_leaves` /
`checkMach_segWrites`); `reg_roles` lists the producer's role registers (`regRoles_role`); a role
register the step does not write is callee-saved, `sp` or `ctx` (part A, `unwritten_kept`); the
call keeps those (part B, `RowKeep.rowSat_keeps`). The step's writes name every location
`call_clobbers` writes (`hloc`; equal writes, or the same locations with other values). -/
theorem keepW_callClobbers {Holds : Nat → Nat → Prop} {roles : Slice U32}
    {target : BeamcCore.Opt.Target} {ri : beamc_core.mach.RegInfo} {v : alloc.vec.Vec U32}
    {p : mach_verify.segprod.Prod} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {rets : Slice U32}
    {ws : alloc.vec.Vec opt_verify.seg.Write} {writes : List opt_verify.seg.Write}
    {regA regB : Nat → BitVec 64}
    (hri : BeamcCore.CertCheck.mach.reg_info target = ok ri)
    (hrg : mach_verify.segprod.regs_of ri = ok p.ri)
    (hv : mach_verify.segprod.reg_roles target = ok v) (hroles : roles.val = v.val)
    (hin : ∀ r y, Holds r y → ∃ q ∈ roles.val, q.val = r)
    (hcc : mach_verify.segprod.call_clobbers p ar rets = ok (ws, ar'))
    (hloc : ∀ w ∈ ws.val, ∃ w' ∈ writes, w'.loc = w.loc)
    (keep : ∀ q : U32, CsrX86 q ∨ q = UScalar.cast .U32 p.ri.sp ∨ q = UScalar.cast .U32 p.ri.ctx →
      regB q.val = regA q.val) :
    ∀ r y, Holds r y →
      (∀ j (hj : j < writes.length) (r' : U32), writes[j].loc = .Reg r' → r'.val ≠ r) →
      regB r = regA r := by
  intro r y hh hnw
  obtain ⟨q, hq, rfl⟩ := hin r y hh
  have hrole := regRoles_role hri hrg hv q (hroles ▸ hq)
  apply keep q
  apply unwritten_kept hcc hrole
  intro w hw hl
  obtain ⟨w', hw', hl'⟩ := hloc w hw
  obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem hw'
  exact hnw j hj q (by rw [hjw, hl', hl]) rfl

/-! ### `call_clobbers_pinned_kept` (T13 `BifCmp`: the row keeps `heap` / `reds`) -/

theorem pk_loop_eq :
    mach_verify.segprod.call_clobbers_pinned_kept_loop = mach_verify.segprod.call_clobbers_loop := by
  funext rets ws ph i
  unfold mach_verify.segprod.call_clobbers_pinned_kept_loop mach_verify.segprod.call_clobbers_loop
    mach_verify.segprod.call_clobbers_pinned_kept_loop.body mach_verify.segprod.call_clobbers_loop.body
  rfl

theorem callClobbersPK_covers {p : mach_verify.segprod.Prod}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {rets : Slice U32}
    {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.call_clobbers_pinned_kept p ar rets = ok (ws, ar')) :
    RetsIn rets.val ws.val ∧ Covers p rets.val true ws.val := by
  unfold mach_verify.segprod.call_clobbers_pinned_kept at h
  obtain ⟨⟨ph, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨ws1, hws1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [pk_loop_eq] at hws1
  obtain ⟨ws2, hws2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨w, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws3, hws3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨e1, -⟩ := Prod.mk.inj (Result.ok_injective h)
  subst e1
  have r1 := ccLoop hws1
  obtain ⟨p2, c2⟩ := push_caller_saved_none_covers hws2
  have p3 : ws2.val <+: ws3.val := by rw [vec_push_ok hws3]; exact List.prefix_append _ _
  have p13 := p2.trans p3
  exact ⟨fun r hr => by
      obtain ⟨w, hw, hl⟩ := r1 r hr
      exact ⟨w, p13.subset hw, hl⟩,
    c2.mono p3⟩

/-- **Part A for `call_clobbers_pinned_kept`**: an unwritten role register is callee-saved,
`sp`, `ctx`, `heap` or `reds`. -/
theorem unwritten_kept_pk {p : mach_verify.segprod.Prod}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {rets : Slice U32}
    {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.call_clobbers_pinned_kept p ar rets = ok (ws, ar')) {r : U32}
    (hrole : RoleOf p.ri r) (hnw : ∀ w ∈ ws.val, w.loc ≠ .Reg r) :
    CsrX86 r ∨ r = UScalar.cast .U32 p.ri.sp ∨ r = UScalar.cast .U32 p.ri.ctx ∨
      r = UScalar.cast .U32 p.ri.heap ∨ r = UScalar.cast .U32 p.ri.reds := by
  obtain ⟨hR, hC⟩ := callClobbersPK_covers h
  have no : ∀ q, Cov rets.val ws.val q → q ≠ r := by
    rintro q (hq | ⟨w, hw, hl⟩) rfl
    · obtain ⟨w, hw, hl⟩ := hR q hq
      exact hnw w hw hl
    · exact hnw w hw hl
  rcases hrole with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases hcs : CsrX86 (UScalar.cast .U32 x)
    · exact .inl hcs
    · exact absurd rfl (no _ (hC.pool x hx hcs))
  · exact absurd rfl (no _ (hC.falloc x hx))
  · exact absurd rfl (no _ hC.s0)
  · exact absurd rfl (no _ hC.s1)
  · exact absurd rfl (no _ hC.fs0)
  · exact absurd rfl (no _ hC.fs1)
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inr (.inr (.inr (.inr rfl)))
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))

/-- **BAR-NC-KEEP at a `call_clobbers_pinned_kept` barrier step** (T13 `BifCmp`), as
`keepW_callClobbers`, the call also keeping `heap` / `reds` (the row's `regsKept`). -/
theorem keepW_callClobbersPK {Holds : Nat → Nat → Prop} {roles : Slice U32}
    {target : BeamcCore.Opt.Target} {ri : beamc_core.mach.RegInfo} {v : alloc.vec.Vec U32}
    {p : mach_verify.segprod.Prod} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {rets : Slice U32}
    {ws : alloc.vec.Vec opt_verify.seg.Write} {writes : List opt_verify.seg.Write}
    {regA regB : Nat → BitVec 64}
    (hri : BeamcCore.CertCheck.mach.reg_info target = ok ri)
    (hrg : mach_verify.segprod.regs_of ri = ok p.ri)
    (hv : mach_verify.segprod.reg_roles target = ok v) (hroles : roles.val = v.val)
    (hin : ∀ r y, Holds r y → ∃ q ∈ roles.val, q.val = r)
    (hcc : mach_verify.segprod.call_clobbers_pinned_kept p ar rets = ok (ws, ar'))
    (hloc : ∀ w ∈ ws.val, ∃ w' ∈ writes, w'.loc = w.loc)
    (keep : ∀ q : U32, CsrX86 q ∨ q = UScalar.cast .U32 p.ri.sp ∨ q = UScalar.cast .U32 p.ri.ctx ∨
      q = UScalar.cast .U32 p.ri.heap ∨ q = UScalar.cast .U32 p.ri.reds →
      regB q.val = regA q.val) :
    ∀ r y, Holds r y →
      (∀ j (hj : j < writes.length) (r' : U32), writes[j].loc = .Reg r' → r'.val ≠ r) →
      regB r = regA r := by
  intro r y hh hnw
  obtain ⟨q, hq, rfl⟩ := hin r y hh
  have hrole := regRoles_role hri hrg hv q (hroles ▸ hq)
  apply keep q
  apply unwritten_kept_pk hcc hrole
  intro w hw hl
  obtain ⟨w', hw', hl'⟩ := hloc w hw
  obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem hw'
  exact hnw j hj q (by rw [hjw, hl', hl]) rfl

end BeamcProofs.CertCheck.BarNcKeep
