import BeamcProofs.Top.NarrowTryCallSites

/-!
# `GoodE` preservation across `write` and `lift_runtime` (`NarrowTryRuntimeSites`)

Covers `write_goodE` and `lift_runtime_goodE` (all branches: `108` `ReRaise`, `161` `RawRaise`,
`160` `BuildStacktrace`, `133` `BsInitWritable`, `175`/`173`/`176`/`174` recv-marker ops).
-/

namespace BeamcProofs.Top.NarrowTryRuntimeSites

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.NarrowRawTryEdges (GoodE exc_edge_goodE)
open BeamcProofs.Top.NarrowTryEdgesWalk (edgeOk_none terminate_goodE prim0_goodE)
open BeamcProofs.Top.NarrowTryCallEdges (goodE_of_fields clobber_x_goodE)
open BeamcProofs.Top.NarrowTryCallSites (prim1_goodE read_goodE)
open BeamcProofs.Top.NarrowRowsBase (HoldsN)

/-- `FnLift.write` preserves `GoodE` (only modifies `regs`). -/
theorem write_goodE {m : beam.BeamModule} (self : FnLift) (input : LiftInput) (a : beam.BeamArg)
    (v : ssa.ValId) (idx : Usize) :
    HoldsN (FnLift.write self input a v idx) (fun out => GoodE m out.2) (GoodE m self) := by
  rintro hg ⟨r, after⟩ run
  unfold FnLift.write at run
  obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | none =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact hg
  | some reg =>
    dsimp only at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact goodE_of_fields hg rfl rfl rfl rfl

/-- `FnLift.lift_runtime` preserves `GoodE` on a `Certified` module. -/
theorem lift_runtime_goodE {state after : FnLift} {input : LiftInput}
    {a : Slice beam.BeamArg} {op : U16} {idx : Usize}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (fits : state.blocks.val.length < 2 ^ 32)
    (hg : GoodE input.m state)
    (run : FnLift.lift_runtime state input a op idx = ok (.Ok (), after)) :
    GoodE input.m after := by
  unfold FnLift.lift_runtime at run
  by_cases h108 : op = 108#u16
  · subst h108
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok] at run
    | Ok val =>
      obtain ⟨hg1, hlen1⟩ := read_goodE state input _ idx hg (core.result.Result.Ok val, s1) readRun
      simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨r1, s2⟩, readRun1, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r1 with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at run
      | Ok val1 =>
        obtain ⟨hg2, hlen2⟩ := read_goodE s1 input _ idx hg1 (core.result.Result.Ok val1, s2) readRun1
        simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        obtain ⟨⟨r2, s3⟩, excRun, run⟩ := (bind_eq_ok _ _ _).mp run
        cases r2 with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok] at run
        | Ok val2 =>
          obtain ⟨hg3, hEdge3⟩ := exc_edge_goodE code (by rw [hlen2, hlen1]; exact fits) hg2 excRun
          simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
          simp only [lift, bind_ok] at run
          obtain ⟨s4, pRun, run⟩ := (bind_eq_ok _ _ _).mp run
          have hg4 := prim0_goodE s3 ssa.PrimOp.ReRaise _ val2 hEdge3 hg3 s4 pRun
          obtain ⟨s5, tRun, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact terminate_goodE s4 ssa.SsaTerm.Unreachable hg4 s5 tRun
  · by_cases h161 : op = 161#u16
    · subst h161
      obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at run
      | Ok val =>
        simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        obtain ⟨⟨r1, s1⟩, excRun, run⟩ := (bind_eq_ok _ _ _).mp run
        cases r1 with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok] at run
        | Ok val1 =>
          obtain ⟨hg1, hEdge1⟩ := exc_edge_goodE code fits hg excRun
          simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
          obtain ⟨⟨d, s2⟩, pRun, run⟩ := (bind_eq_ok _ _ _).mp run
          have hg2 := prim1_goodE s1 ssa.PrimOp.RawRaise val ssa.ValType.Term val1 hEdge1 hg1 (d, s2) pRun
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact goodE_of_fields hg2 rfl rfl rfl rfl
    · by_cases h160 : op = 160#u16
      · subst h160
        obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases r with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok] at run
        | Ok val =>
          simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
          simp only [lift, bind_ok] at run
          obtain ⟨⟨d, s1⟩, pRun, run⟩ := (bind_eq_ok _ _ _).mp run
          have hg1 := prim1_goodE state ssa.PrimOp.BuildStacktrace _ ssa.ValType.Term none
            (edgeOk_none _ _) hg (d, s1) pRun
          obtain ⟨s2, cRun, run⟩ := (bind_eq_ok _ _ _).mp run
          have hg2 := clobber_x_goodE s1 hg1 s2 cRun
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact goodE_of_fields hg2 rfl rfl rfl rfl
      · by_cases h133 : op = 133#u16
        · subst h133
          obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
          cases r with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_ok] at run
          | Ok val =>
            simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
            simp only [lift, bind_ok] at run
            obtain ⟨⟨d, s1⟩, pRun, run⟩ := (bind_eq_ok _ _ _).mp run
            have hg1 := prim1_goodE state ssa.PrimOp.BsInitWritable _ ssa.ValType.Term none
              (edgeOk_none _ _) hg (d, s1) pRun
            obtain ⟨s2, cRun, run⟩ := (bind_eq_ok _ _ _).mp run
            have hg2 := clobber_x_goodE s1 hg1 s2 cRun
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
            exact goodE_of_fields hg2 rfl rfl rfl rfl
        · by_cases h175 : op = 175#u16
          · subst h175
            obtain ⟨⟨d, s1⟩, pRun, run⟩ := (bind_eq_ok _ _ _).mp run
            have hg1 := prim1_goodE state ssa.PrimOp.RecvMarkerReserve _ ssa.ValType.Term none
              (edgeOk_none _ _) hg (d, s1) pRun
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨⟨r, s2⟩, wRun, run⟩ := (bind_eq_ok _ _ _).mp run
            have hg2 := write_goodE s1 input _ d idx hg1 (r, s2) wRun
            cases r with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from, bind_ok] at run
            | Ok _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
              subst run
              exact hg2
          · by_cases h173 : op = 173#u16
            · subst h173
              obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
              cases r with
              | Err _ =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from, bind_ok] at run
              | Ok val =>
                obtain ⟨hg1, _⟩ := read_goodE state input _ idx hg (core.result.Result.Ok val, s1) readRun
                simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
                obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
                obtain ⟨⟨r1, s2⟩, readRun1, run⟩ := (bind_eq_ok _ _ _).mp run
                cases r1 with
                | Err _ =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame.from, bind_ok] at run
                | Ok val1 =>
                  obtain ⟨hg2, _⟩ := read_goodE s1 input _ idx hg1 (core.result.Result.Ok val1, s2) readRun1
                  simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
                  simp only [lift, bind_ok] at run
                  obtain ⟨s3, pRun, run⟩ := (bind_eq_ok _ _ _).mp run
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                  exact prim0_goodE s2 ssa.PrimOp.RecvMarkerBind _ none (edgeOk_none _ _) hg2 s3 pRun
            · by_cases h176 : op = 176#u16 ∨ op = 174#u16
              · rcases h176 with rfl | rfl <;>
                (obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
                 obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
                 cases r with
                 | Err _ =>
                   simp [core.result.Result.Insts.CoreOpsTry.branch,
                     core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                     core.convert.FromSame.from, bind_ok] at run
                 | Ok val =>
                   obtain ⟨hg1, _⟩ := read_goodE state input _ idx hg (core.result.Result.Ok val, s1) readRun
                   simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
                   obtain ⟨pop, _, run⟩ := (bind_eq_ok _ _ _).mp run
                   simp only [lift, bind_ok] at run
                   obtain ⟨s2, pRun, run⟩ := (bind_eq_ok _ _ _).mp run
                   obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                   exact prim0_goodE s1 pop _ none (edgeOk_none _ _) hg1 s2 pRun)
              · rcases not_or.mp h176 with ⟨h176, h174⟩
                split at run <;> try contradiction
                simp at run

end BeamcProofs.Top.NarrowTryRuntimeSites
