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
    · simp only [hs, hc, ↓reduceIte, lift, bind_ok] at h
      exact ⟨hs, hc, (core.result.Result.Ok.inj (Result.ok_injective h)).symm⟩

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
