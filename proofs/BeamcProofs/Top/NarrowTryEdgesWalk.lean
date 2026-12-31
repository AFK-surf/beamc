import BeamcProofs.Top.NarrowTryEdgesOk
import BeamcProofs.Top.NarrowRowsBase

/-!
# Walking `GoodE` across `FnLift` exception-edge sites (`NarrowTryEdgesWalk`)

Provides `EdgeOk`, `GoodE` wrappers for `terminate_block` finishers (`finish_return`, `finish_raise`,
`finish_jump`, `finish_branch`, `finish_switch`, `finish_tail_call`), `exc_edge_edgeOk`,
`fail_edge_zero_edgeOk`, and `raise_error_goodE`.
-/

namespace BeamcProofs.Top.NarrowTryEdgesWalk

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok deref_val vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.NarrowRawTryEdges (TryTrampoline PendingTryEdgeOk CurUnreachable GoodE
  emit_goodE exc_edge_goodE)
open BeamcProofs.Top.NarrowTryEdgesOk (emit_none_goodE new_val_goodE new_block_goodE
  terminate_block_goodE)
open BeamcProofs.Top.NarrowRowsBase (HoldsN)

/-- Every `some e` carried by an optional edge is a `TryTrampoline` in `s`. -/
def EdgeOk (m : beam.BeamModule) (s : FnLift) (fail : Option ssa.BlockId) : Prop :=
  ∀ e, fail = some e → TryTrampoline m s e

theorem edgeOk_none (m : beam.BeamModule) (s : FnLift) : EdgeOk m s none :=
  fun _ h => nomatch h

/-- `FnLift.exc_edge` preserves `GoodE` and returns an `EdgeOk` edge. -/
theorem exc_edge_edgeOk {state after : FnLift} {input : LiftInput} {index : Usize}
    {res : Option ssa.BlockId}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (fits : state.blocks.val.length < 2 ^ 32)
    (hg : GoodE input.m state)
    (run : FnLift.exc_edge state input index = ok (.Ok res, after)) :
    GoodE input.m after ∧ EdgeOk input.m after res :=
  exc_edge_goodE code fits hg run

/-- `FnLift.fail_edge` on a non-nonzero label (in particular `Label 0#u32`) delegates to
`FnLift.exc_edge`, preserving `GoodE` and returning an `EdgeOk` edge. -/
theorem fail_edge_zero_edgeOk {state after : FnLift} {input : LiftInput} {a : beam.BeamArg}
    {index : Usize} {res : Option ssa.BlockId}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (fits : state.blocks.val.length < 2 ^ 32)
    (notNZ : ∀ l : U32, a = .Label l → l = 0#u32)
    (hg : GoodE input.m state)
    (run : FnLift.fail_edge state input a index = ok (.Ok res, after)) :
    GoodE input.m after ∧ EdgeOk input.m after res := by
  unfold FnLift.fail_edge at run
  cases a with
  | Label l =>
    have hl : l = 0#u32 := notNZ l rfl
    subst hl
    exact exc_edge_goodE code fits hg run
  | _ => exact exc_edge_goodE code fits hg run

private theorem vec_deref_eq_slice {α : Type} (v : alloc.vec.Vec α) : v.deref = v.slice := by
  apply Slice.ext
  show (Slice.from v.val v.property).val = v.slice.val
  rw [Slice.from_val]
  rfl

/-- `FnLift.terminate` preserves `PendingTryEdgeOk` and clears `cur`. -/
theorem terminate_goodE {m : beam.BeamModule} (self : FnLift) (term : ssa.SsaTerm) :
    HoldsN (FnLift.terminate self term) (GoodE m) (GoodE m self) := by
  intro hg after run
  unfold FnLift.terminate at run
  simp only [lift, bind_ok] at run
  obtain ⟨out, termRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  exact terminate_block_goodE self term out hg (by rw [vec_deref_eq_slice]; exact termRun)

/-- `ssa.lift.finish_return` preserves `GoodE` (updating `blocks` and `cur`). -/
theorem finish_return_goodE {m : beam.BeamModule} (self : FnLift) (val : ssa.ValId)
    (out : Slice ssa.SsaBlock × Option U32) (hg : GoodE m self)
    (run : ssa.lift.finish_return self.blocks.deref self.cur val = ok out) :
    GoodE m { self with blocks := { slice := out.1 }, cur := out.2 } := by
  unfold ssa.lift.finish_return at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  exact terminate_block_goodE self _ out hg run

/-- `ssa.lift.finish_raise` preserves `GoodE`. -/
theorem finish_raise_goodE {m : beam.BeamModule} (self : FnLift) (cls : U64) (reason : ssa.ValId)
    (out : Slice ssa.SsaBlock × Option U32) (hg : GoodE m self)
    (run : ssa.lift.finish_raise self.blocks.deref self.cur cls reason = ok out) :
    GoodE m { self with blocks := { slice := out.1 }, cur := out.2 } :=
  terminate_block_goodE self _ out hg run

/-- `ssa.lift.finish_jump` preserves `GoodE`. -/
theorem finish_jump_goodE {m : beam.BeamModule} (self : FnLift) (target : ssa.BlockId)
    (args : alloc.vec.Vec ssa.ValId)
    (out : Slice ssa.SsaBlock × Option U32) (hg : GoodE m self)
    (run : ssa.lift.finish_jump self.blocks.deref self.cur target args = ok out) :
    GoodE m { self with blocks := { slice := out.1 }, cur := out.2 } :=
  terminate_block_goodE self _ out hg run

/-- `ssa.lift.finish_switch` preserves `GoodE`. -/
theorem finish_switch_goodE {m : beam.BeamModule} (self : FnLift) (val : ssa.ValId)
    (kind : ssa.SwitchKind) (cases : alloc.vec.Vec ssa.SwitchCase) (target : ssa.BlockId)
    (args : alloc.vec.Vec ssa.ValId)
    (out : Slice ssa.SsaBlock × Option U32) (hg : GoodE m self)
    (run : ssa.lift.finish_switch self.blocks.deref self.cur val kind cases target args = ok out) :
    GoodE m { self with blocks := { slice := out.1 }, cur := out.2 } :=
  terminate_block_goodE self _ out hg run

/-- `ssa.lift.finish_tail_call` preserves `GoodE`. -/
theorem finish_tail_call_goodE {m : beam.BeamModule} (self : FnLift)
    (target : ssa.lift.CallTarget) (args : alloc.vec.Vec ssa.ValId)
    (out : Slice ssa.SsaBlock × Option U32) (hg : GoodE m self)
    (run : ssa.lift.finish_tail_call self.blocks.deref self.cur target args = ok out) :
    GoodE m { self with blocks := { slice := out.1 }, cur := out.2 } := by
  unfold ssa.lift.finish_tail_call at run
  obtain ⟨term, _, run⟩ := (bind_eq_ok _ _ _).mp run
  exact terminate_block_goodE self term out hg run

/-- `FnLift.prim0` preserves `GoodE` when its optional edge is `EdgeOk`. -/
theorem prim0_goodE {m : beam.BeamModule} (self : FnLift) (op : ssa.PrimOp)
    (args : alloc.vec.Vec ssa.ValId) (fail : Option ssa.BlockId)
    (hfail : EdgeOk m self fail) :
    HoldsN (FnLift.prim0 self op args fail) (GoodE m) (GoodE m self) := by
  intro hg after run
  unfold FnLift.prim0 at run
  obtain ⟨ins, insRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have hedge : ∀ raw, ssa.verify.instr_edge ins = ok (some raw) → TryTrampoline m self raw := by
    intro raw hraw
    unfold ssa.lift.effect_primitive at insRun
    obtain rfl := Result.ok_injective insRun
    simp only [ssa.verify.instr_edge] at hraw
    exact hfail raw (Result.ok_injective hraw)
  exact emit_goodE hg hedge run

/-- `FnLift.raise_error` preserves `GoodE` on a `Certified` module. -/
theorem raise_error_goodE {state after : FnLift} {input : LiftInput} {reason : ssa.ValId}
    {index : Usize}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (fits : state.blocks.val.length < 2 ^ 32)
    (hg : GoodE input.m state)
    (run : FnLift.raise_error state input reason index = ok (.Ok (), after)) :
    GoodE input.m after := by
  unfold FnLift.raise_error at run
  obtain ⟨⟨r, s1⟩, excRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok] at run
  | Ok val =>
    obtain ⟨hg1, hEdge⟩ := exc_edge_goodE code fits hg excRun
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    cases val with
    | none =>
      simp only [lift, bind_ok] at run
      obtain ⟨out, termRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact finish_raise_goodE s1 beamc_core.abi.EXC_ERROR reason out hg1 (by rw [vec_deref_eq_slice]; exact termRun)
    | some e =>
      simp only [lift, bind_ok] at run
      obtain ⟨s2, pRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have hg2 : GoodE input.m s2 := prim0_goodE s1 _ _ (some e) hEdge hg1 s2 pRun
      obtain ⟨s3, tRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact terminate_goodE s2 ssa.SsaTerm.Unreachable hg2 s3 tRun

end BeamcProofs.Top.NarrowTryEdgesWalk
