import BeamcCore.CertCheck.Funs
import BeamcProofs.Ssa.VerifyCommon
import BeamcProofs.Opt.EscapeLoop

/-! # E2, the producer half of the data ops (LV)

What the extracted segment producer `mach_verify.segprod.one_op` emits for one data MachOp, read
off `= ok` (no termination needed). With the machine half (`RouteB/Checker/MachStepEffect.lean`:
`StepEffect` from each op's `MachStep`), it gives E2's translation lemma for the op. This file
starts with the write helpers and `MovRR` / `MovRI`, the template for the rest of the data class
(T1a / T1b / T2 / T3) and for L1's control class (T4, T7–T10). -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodData

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

/-- `reg_write`: a write of `r` that is neither `sp` nor `ctx`, as a `Reg` location. -/
theorem reg_write_ok {p : mach_verify.segprod.Prod} {r : U8} {v : U32} {w : opt_verify.seg.Write}
    (h : mach_verify.segprod.reg_write p r v = ok (.Ok w)) :
    r ≠ p.ri.sp ∧ r ≠ p.ri.ctx ∧ w = { loc := .Reg (UScalar.cast .U32 r), val := v } := by
  unfold mach_verify.segprod.reg_write at h
  by_cases hs : r = p.ri.sp
  · simp [hs] at h
  · by_cases hc : r = p.ri.ctx
    · simp [hs, hc] at h
    · simp only [hs, hc, ↓reduceIte] at h
      obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
      by_cases hb : b = true
      · simp only [hb, ↓reduceIte, lift, bind_ok] at h
        exact ⟨hs, hc, (core.result.Result.Ok.inj (Result.ok_injective h)).symm⟩
      · simp [hb] at h

/-- The target's register roles a step may write (`segprod::is_role_reg`): a scratch GPR or FP
register, `heap`, `reds`, an allocatable GPR or FP register. -/
def RoleReg (p : mach_verify.segprod.Prod) (r : U8) : Prop :=
  r = p.ri.s0 ∨ r = p.ri.s1 ∨ r = p.ri.fs0 ∨ r = p.ri.fs1 ∨ r = p.ri.heap ∨ r = p.ri.reds ∨
    r ∈ p.ri.pool.val ∨ r ∈ p.ri.falloc.val

theorem role_loop_body {v : alloc.vec.Vec U8} {r : U8} {init f : Bool} {j : Usize}
    {y' : Bool × Usize} (inv : f = true → init = true ∨ r ∈ v.val)
    (h : mach_verify.segprod.is_role_reg_loop0.body v r f j = ok (cont y')) :
    y'.1 = true → init = true ∨ r ∈ v.val := by
  unfold mach_verify.segprod.is_role_reg_loop0.body at h
  by_cases hc : j < alloc.vec.Vec.len v
  · rw [if_pos hc] at h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨f1, hf1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨j1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq] at e
    subst e
    intro ht
    by_cases hx : i1 = r
    · obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi1
      right
      rw [← hx, he]
      exact List.getElem_mem hlt
    · rw [if_neg hx] at hf1
      cases Result.ok_injective hf1
      exact inv ht
  · rw [if_neg hc] at h
    cases Result.ok_injective h

theorem role_loop_done {v : alloc.vec.Vec U8} {r : U8} {init f : Bool} {j : Usize} {b : Bool}
    (inv : f = true → init = true ∨ r ∈ v.val)
    (h : mach_verify.segprod.is_role_reg_loop0.body v r f j = ok (done b)) :
    b = true → init = true ∨ r ∈ v.val := by
  unfold mach_verify.segprod.is_role_reg_loop0.body at h
  by_cases hc : j < alloc.vec.Vec.len v
  · rw [if_pos hc] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  · rw [if_neg hc] at h
    have e := Result.ok_injective h
    simp only [ControlFlow.done.injEq] at e
    subst e
    exact inv

/-- `is_role_reg`'s search loop: found only from its start value or a member. -/
theorem role_loop {v : alloc.vec.Vec U8} {r : U8} {init b : Bool}
    (h : mach_verify.segprod.is_role_reg_loop0 v r init 0#usize = ok b) :
    b = true → init = true ∨ r ∈ v.val := by
  unfold mach_verify.segprod.is_role_reg_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : Bool × Usize) => mach_verify.segprod.is_role_reg_loop0.body v r y.1 y.2)
    (fun y => y.1 = true → init = true ∨ r ∈ v.val) (fun b => b = true → init = true ∨ r ∈ v.val)
    ?_ ?_ (init, 0#usize) b (fun hi => .inl hi) h
  · intro y y' hy hb
    exact role_loop_body hy hb
  · intro y b' hy hb
    exact role_loop_done hy hb

theorem role_loop1_eq :
    mach_verify.segprod.is_role_reg_loop1 = mach_verify.segprod.is_role_reg_loop0 := by
  funext v r f k
  unfold mach_verify.segprod.is_role_reg_loop1 mach_verify.segprod.is_role_reg_loop0
    mach_verify.segprod.is_role_reg_loop1.body mach_verify.segprod.is_role_reg_loop0.body
  rfl

/-- **`is_role_reg` holds only of the target's register roles.** -/
theorem is_role_reg_true {p : mach_verify.segprod.Prod} {r : U8} {b : Bool}
    (h : mach_verify.segprod.is_role_reg p r = ok b) : b = true → RoleReg p r := by
  unfold mach_verify.segprod.is_role_reg at h
  rw [role_loop1_eq] at h
  obtain ⟨f0, hf0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨f1, hf1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨f2, hf2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨f3, hf3, h⟩ := (bind_eq_ok _ _ _).mp h
  intro hb
  unfold RoleReg
  rcases role_loop h hb with h3 | hfa
  · rcases role_loop hf3 h3 with h2 | hpo
    · -- the scalar checks
      by_cases e1 : r = p.ri.heap
      · exact .inr (.inr (.inr (.inr (.inl e1))))
      by_cases e2 : r = p.ri.reds
      · exact .inr (.inr (.inr (.inr (.inr (.inl e2)))))
      simp only [e1, e2, ↓reduceIte] at hf2
      cases Result.ok_injective hf2
      by_cases e3 : r = p.ri.fs0
      · exact .inr (.inr (.inl e3))
      by_cases e4 : r = p.ri.fs1
      · exact .inr (.inr (.inr (.inl e4)))
      simp only [e3, e4, ↓reduceIte] at hf1
      cases Result.ok_injective hf1
      by_cases e5 : r = p.ri.s0
      · exact .inl e5
      by_cases e6 : r = p.ri.s1
      · exact .inr (.inl e6)
      simp only [e5, e6, ↓reduceIte] at hf0
      cases Result.ok_injective hf0
      cases h2
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hpo))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr hfa))))))

/-- **`reg_write` writes only a register role** (BAR-NC-KEEP: the registers a segment step writes
are the ones `call_clobbers` and the runtime row account for). -/
theorem reg_write_role {p : mach_verify.segprod.Prod} {r : U8} {v : U32} {w : opt_verify.seg.Write}
    (h : mach_verify.segprod.reg_write p r v = ok (.Ok w)) : RoleReg p r := by
  unfold mach_verify.segprod.reg_write at h
  by_cases hs : r = p.ri.sp
  · simp [hs] at h
  · by_cases hc : r = p.ri.ctx
    · simp [hs, hc] at h
    · simp only [hs, hc, ↓reduceIte] at h
      obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
      by_cases hbt : b = true
      · exact is_role_reg_true hb hbt
      · simp [hbt] at h

/-- `one`: a one-element vector. -/
theorem one_ok {T : Type} {a : T} {v : alloc.vec.Vec T} (h : mach_verify.segprod.one a = ok v) :
    v.val = [a] := by
  unfold mach_verify.segprod.one at h
  have := BeamcProofs.Ssa.push_ok _ _ _ h
  simpa using this

/-- **`MovRR dst src`** emits one `Float` step writing `Reg dst` the node `reg` reads `src` as
(`Ctx`, the stack pointer's node, or `InReg src`), and keeps everything else. -/
theorem one_op_movRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {dst src : U8} {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRR dst src) pos sp start onPath first prev sub =
      ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    ∃ v, mach_verify.segprod.reg p ar src sp = ok (v, ar') ∧ dst ≠ p.ri.sp ∧ dst ≠ p.ri.ctx ∧
      kind = .Float ∧ ws.val = [{ loc := .Reg (UScalar.cast .U32 dst), val := v }] ∧
      p' = p ∧ sp' = sp ∧ onPath' = onPath ∧ first' = first ∧ prev' = prev ∧ sub' = sub := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨⟨v, ar1⟩, hreg, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    have := Result.ok_injective h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, -⟩ := this
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr1
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
    obtain ⟨hs, hc, rfl⟩ := reg_write_ok hw
    exact ⟨v, hreg, hs, hc, rfl, one_ok hv1, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BeamcProofs.CertCheck.SegprodData
