import BeamcProofs.Top.NarrowTryAll
import BeamcProofs.Top.NarrowTryLabelRow
import BeamcProofs.Top.Narrow

/-!
# `GoodE` across `lift_instr`, `lift_block`, `lift_all`, and `handlerEdgesOk_of_run` (`NarrowTryRun`)

Combines the green `NarrowTry*` stack (`NarrowTryData`, `NarrowTryBitstring`, `NarrowTryBase`,
`NarrowTryWorkers`, `NarrowTryCallSites`, `NarrowTryRuntimeSites`, `NarrowTryOtherSites`,
`NarrowTryRecordBifSites`, `NarrowTryBsMatch`, `NarrowTryAll`) with `NarrowRowsAll`'s
`certified_not_recv_or_float` to walk `lift_instr`, `lift_block`, `lift_all`, and discharge
`NarrowHandlerEdge.HandlerEdgesOk` for every function lifted in a certified run.
-/

namespace BeamcProofs.Top.NarrowTryRun

set_option maxHeartbeats 3000000

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok deref_val vidx_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftHandlerOrigin (PushedRow RowsOk)
open BeamcProofs.Top.NarrowRawTryEdges (GoodE)
open BeamcProofs.Top.NarrowTryBase
open BeamcProofs.Top.NarrowTryWorkers
open BeamcProofs.Top.NarrowTryAll (EffsPushed)

private theorem res_err_ne_ok {α : Type} {res : core.result.Result Never beamc_core.CompileError}
    {v : α} {r : core.result.Result α beamc_core.CompileError}
    (hr : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame beamc_core.CompileError) res = ok r)
    (hok : r = .Ok v) : False := by
  cases res with
  | Ok n => nomatch n
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hr
    obtain ⟨_, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
    have := Result.ok_injective hr
    rw [hok] at this; cases this

private theorem read_f_goodE (self : FnLift) (input : LiftInput)
    (a : beam.BeamArg) (idx : Usize) :
    HoldsG (FnLift.read_f self input a idx) (fun out => GoodELen input.m self out.2) True := by
  intro ⟨r, after⟩ _ run
  unfold FnLift.read_f at run
  cases a with
  | FReg _ =>
    simp only at run
    obtain ⟨rid, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases rid with
    | none =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact goodELen_refl input.m self
    | some _ =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact goodELen_refl input.m self
  | FloatBits b =>
    simp only [bind_ok] at run
    obtain ⟨⟨d, s1⟩, nv, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨s2, em, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact goodELen_trans (WorkerE.new_val self .F64 (d, s1) trivial nv)
      (WorkerE.emit s1 (.ConstFloatBits d b) rfl s2 trivial em)
  | LiteralRef _ =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨node, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases node with
    | FloatBits b =>
      simp only [bind_ok] at run
      obtain ⟨⟨d, s1⟩, nv, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨s2, em, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact goodELen_trans (WorkerE.new_val self .F64 (d, s1) trivial nv)
        (WorkerE.emit s1 (.ConstFloatBits d b) rfl s2 trivial em)
    | _ =>
      simp only [bind_ok] at run
      obtain ⟨⟨rr, s1⟩, rd, run⟩ := (bind_eq_ok _ _ _).mp run
      have g1 := WorkerE.read self input _ idx rfl (rr, s1) trivial rd
      obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
      cases rr with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact g1
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        simp only [lift, bind_ok] at run
        obtain ⟨⟨_, s2⟩, pr, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact goodELen_trans g1 (WorkerE.prim1_non_try s1 .FloatUnbox _ .F64 none (by intro h; cases h) _ trivial pr)
  | _ =>
    simp only [bind_ok] at run
    obtain ⟨⟨rr, s1⟩, rd, run⟩ := (bind_eq_ok _ _ _).mp run
    have g1 := WorkerE.read self input _ idx rfl (rr, s1) trivial rd
    obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
    cases rr with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact g1
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      simp only [lift, bind_ok] at run
      obtain ⟨⟨_, s2⟩, pr, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact goodELen_trans g1 (WorkerE.prim1_non_try s1 .FloatUnbox _ .F64 none (by intro h; cases h) _ trivial pr)

private theorem lift_float_goodE {m : beam.BeamModule} (self : FnLift) (input : LiftInput)
    (a : Slice beam.BeamArg) (op : U16) (idx : Usize)
    (hm : m = input.m) (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins) :
    HoldsG (FnLift.lift_float self input a op idx)
      (fun out => ∀ u, out.1 = .Ok u → GoodELen m self out.2) True := by
  subst hm
  intro out _ run u hok
  have hwrap : ∀ {s : FnLift} {r : core.result.Result Unit beamc_core.CompileError}
      {out' : core.result.Result Unit beamc_core.CompileError × FnLift},
      (do
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue _ => ok (.Ok (), s)
        | .Break res => do
          let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame beamc_core.CompileError) res
          ok (r2, s)) = ok out' → out'.2 = s := by
    intro s r out' h
    obtain ⟨cf, cfRun, h⟩ := (bind_eq_ok _ _ _).mp h
    cases r with
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      exact (Prod.mk.inj (Result.ok_injective h)).2.symm
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  unfold FnLift.lift_float at run
  by_cases h96 : op = 96#u16
  · subst h96; dsimp only at run
    obtain ⟨ba, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨src_f, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨ba1, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨dst_f, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases src_f <;> cases dst_f <;> simp only [↓reduceIte, Bool.false_eq_true] at run
    · obtain ⟨⟨r0, s1⟩, rd, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r0 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
        exact (res_err_ne_ok (heq ▸ hr1) hok).elim
      | Ok v =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨⟨rw0, s2⟩, wr, run⟩ := (bind_eq_ok _ _ _).mp run
        rw [hwrap run]
        exact goodELen_trans (WorkerE.read self input ba idx rfl (.Ok v, s1) trivial rd)
          (WorkerE.write s1 input ba1 v idx rfl (rw0, s2) trivial wr)
    · obtain ⟨⟨r0, s1⟩, rd, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r0 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
        exact (res_err_ne_ok (heq ▸ hr1) hok).elim
      | Ok v =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨⟨rw0, s2⟩, wr, run⟩ := (bind_eq_ok _ _ _).mp run
        rw [hwrap run]
        exact goodELen_trans (read_f_goodE self input ba idx _ trivial rd)
          (WorkerE.write s1 input ba1 v idx rfl (rw0, s2) trivial wr)
    · obtain ⟨⟨r0, s1⟩, rd, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r0 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
        exact (res_err_ne_ok (heq ▸ hr1) hok).elim
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨d, s2⟩, pr, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨rw0, s3⟩, wr, run⟩ := (bind_eq_ok _ _ _).mp run
        rw [hwrap run]
        exact goodELen_trans (read_f_goodE self input ba idx _ trivial rd)
          (goodELen_trans (WorkerE.prim1_non_try s1 .FloatBox _ .Term none (by intro h; cases h) _ trivial pr)
            (WorkerE.write s2 input ba1 d idx rfl (rw0, s3) trivial wr))
    · obtain ⟨⟨r0, s1⟩, rd, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r0 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
        exact (res_err_ne_ok (heq ▸ hr1) hok).elim
      | Ok v =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨⟨rw0, s2⟩, wr, run⟩ := (bind_eq_ok _ _ _).mp run
        rw [hwrap run]
        exact goodELen_trans (read_f_goodE self input ba idx _ trivial rd)
          (WorkerE.write s1 input ba1 v idx rfl (rw0, s2) trivial wr)
  by_cases h97 : op = 97#u16
  · subst h97; dsimp only at run
    obtain ⟨ba, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r0, s1⟩, rd, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r0 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
      exact (res_err_ne_ok (heq ▸ hr1) hok).elim
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      obtain ⟨⟨r1, s2⟩, ex, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨cf1, hcf1, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r1 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
        obtain rfl := Result.ok_injective hcf1
        obtain ⟨r2, hr2, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
        exact (res_err_ne_ok (heq ▸ hr2) hok).elim
      | Ok e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
        obtain rfl := Result.ok_injective hcf1
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨d, s3⟩, pr, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨ba1, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨rw0, s4⟩, wr, run⟩ := (bind_eq_ok _ _ _).mp run
        rw [hwrap run]
        exact goodELen_trans (WorkerE.read self input ba idx rfl (.Ok _, s1) trivial rd)
          (goodELen_trans (WorkerE.exc_edge s1 input idx rfl code (.Ok e, s2) trivial ex e rfl)
            (goodELen_trans (WorkerE.prim1_non_try s2 .FloatFromTerm _ .F64 e (by intro h; cases h) _ trivial pr)
              (WorkerE.write s3 input ba1 d idx rfl (rw0, s4) trivial wr)))
  by_cases h102 : op = 102#u16
  · subst h102; dsimp only at run
    obtain ⟨ba, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r0, s1⟩, rd, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r0 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
      exact (res_err_ne_ok (heq ▸ hr1) hok).elim
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      obtain ⟨⟨r1, s2⟩, ex, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨cf1, hcf1, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r1 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
        obtain rfl := Result.ok_injective hcf1
        obtain ⟨r2, hr2, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
        exact (res_err_ne_ok (heq ▸ hr2) hok).elim
      | Ok e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
        obtain rfl := Result.ok_injective hcf1
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨d, s3⟩, pr, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨ba1, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨rw0, s4⟩, wr, run⟩ := (bind_eq_ok _ _ _).mp run
        rw [hwrap run]
        exact goodELen_trans (read_f_goodE self input ba idx _ trivial rd)
          (goodELen_trans (WorkerE.exc_edge s1 input idx rfl code (.Ok e, s2) trivial ex e rfl)
            (goodELen_trans (WorkerE.prim1_non_try s2 (.FloatArith .Neg) _ .F64 e (by intro h; cases h) _ trivial pr)
              (WorkerE.write s3 input ba1 d idx rfl (rw0, s4) trivial wr)))
  have hbin : ∀ {fop : ssa.FloatOp},
      (do
        let ba ← Slice.index_usize a 1#usize
        let (r, s1) ← FnLift.read_f self input ba idx
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val => do
          let ba1 ← Slice.index_usize a 2#usize
          let (r1, s2) ← FnLift.read_f s1 input ba1 idx
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | .Continue val1 => do
            let (r2, s3) ← FnLift.exc_edge s2 input idx
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | .Continue val2 => do
              let y ← lift (Std.Array.to_slice (Array.make 2#usize [val, val1] : Array ssa.ValId 2#usize))
              let ret := alloc.slice.Slice.into_vec y
              let (d, s4) ← FnLift.prim1 s3 (ssa.PrimOp.FloatArith fop) ret ssa.ValType.F64 val2
              let ba2 ← Slice.index_usize a 3#usize
              let (r3, s5) ← FnLift.write s4 input ba2 d idx
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf3 with
              | .Continue _ => ok (.Ok (), s5)
              | .Break res => do
                let r4 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame beamc_core.CompileError) res
                ok (r4, s5)
            | .Break res => do
              let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame beamc_core.CompileError) res
              ok (r3, s3)
          | .Break res => do
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame beamc_core.CompileError) res
            ok (r2, s2)
        | .Break res => do
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame beamc_core.CompileError) res
          ok (r1, s1)) = ok out → GoodELen input.m self out.2 := by
    intro fop br
    obtain ⟨ba, _, br⟩ := (bind_eq_ok _ _ _).mp br
    obtain ⟨⟨r0, s1⟩, rd, br⟩ := (bind_eq_ok _ _ _).mp br
    obtain ⟨cf, hcf, br⟩ := (bind_eq_ok _ _ _).mp br
    cases r0 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      obtain ⟨r1, hr1, br⟩ := (bind_eq_ok _ _ _).mp br
      obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective br)
      exact (res_err_ne_ok (heq ▸ hr1) hok).elim
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      obtain ⟨ba1, _, br⟩ := (bind_eq_ok _ _ _).mp br
      obtain ⟨⟨r1, s2⟩, rd1, br⟩ := (bind_eq_ok _ _ _).mp br
      obtain ⟨cf1, hcf1, br⟩ := (bind_eq_ok _ _ _).mp br
      cases r1 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
        obtain rfl := Result.ok_injective hcf1
        obtain ⟨r2, hr2, br⟩ := (bind_eq_ok _ _ _).mp br
        obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective br)
        exact (res_err_ne_ok (heq ▸ hr2) hok).elim
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
        obtain rfl := Result.ok_injective hcf1
        obtain ⟨⟨r2, s3⟩, ex, br⟩ := (bind_eq_ok _ _ _).mp br
        obtain ⟨cf2, hcf2, br⟩ := (bind_eq_ok _ _ _).mp br
        cases r2 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
          obtain rfl := Result.ok_injective hcf2
          obtain ⟨r3, hr3, br⟩ := (bind_eq_ok _ _ _).mp br
          obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective br)
          exact (res_err_ne_ok (heq ▸ hr3) hok).elim
        | Ok e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
          obtain rfl := Result.ok_injective hcf2
          obtain ⟨_, _, br⟩ := (bind_eq_ok _ _ _).mp br
          obtain ⟨⟨d, s4⟩, pr, br⟩ := (bind_eq_ok _ _ _).mp br
          obtain ⟨ba2, _, br⟩ := (bind_eq_ok _ _ _).mp br
          obtain ⟨⟨rw0, s5⟩, wr, br⟩ := (bind_eq_ok _ _ _).mp br
          rw [hwrap br]
          exact goodELen_trans (read_f_goodE self input ba idx _ trivial rd)
            (goodELen_trans (read_f_goodE s1 input ba1 idx _ trivial rd1)
              (goodELen_trans (WorkerE.exc_edge s2 input idx rfl code (.Ok e, s3) trivial ex e rfl)
                (goodELen_trans (WorkerE.prim1_non_try s3 (.FloatArith fop) _ .F64 e (by intro h; cases h) _ trivial pr)
                  (WorkerE.write s4 input ba2 d idx rfl (rw0, s5) trivial wr))))
  by_cases h98 : op = 98#u16
  · subst h98; dsimp only at run; obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run; exact hbin run
  by_cases h99 : op = 99#u16
  · subst h99; dsimp only at run; obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run; exact hbin run
  by_cases h100 : op = 100#u16
  · subst h100; dsimp only at run; obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run; exact hbin run
  by_cases h101 : op = 101#u16
  · subst h101; dsimp only at run; obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run; exact hbin run
  have b96 : op.bv ≠ 96#16 := fun e => h96 (by cases op; exact congrArg UScalar.mk e)
  have b97 : op.bv ≠ 97#16 := fun e => h97 (by cases op; exact congrArg UScalar.mk e)
  have b98 : op.bv ≠ 98#16 := fun e => h98 (by cases op; exact congrArg UScalar.mk e)
  have b99 : op.bv ≠ 99#16 := fun e => h99 (by cases op; exact congrArg UScalar.mk e)
  have b100 : op.bv ≠ 100#16 := fun e => h100 (by cases op; exact congrArg UScalar.mk e)
  have b101 : op.bv ≠ 101#16 := fun e => h101 (by cases op; exact congrArg UScalar.mk e)
  have b102 : op.bv ≠ 102#16 := fun e => h102 (by cases op; exact congrArg UScalar.mk e)
  split at run <;> first | (exfalso; simp_all) | (cases run)

private theorem branch_continue_eq_ok {α E : Type} {r : core.result.Result α E} {v : α}
    (hb : core.result.Result.Insts.CoreOpsTry.branch r =
      ok (core.ops.control_flow.ControlFlow.Continue v)) : r = .Ok v := by
  cases r with
  | Ok x =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hb
    exact congrArg core.result.Result.Ok
      (core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective hb))
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hb

private theorem close_res_ok {P : Prop} {α E : Type}
    {r : core.result.Result Never E} {u : α}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame E) r = ok (.Ok u)) : P := by
  cases r with
  | Ok x => exact nomatch x
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h

private theorem holdsG_dite_simple {α : Type} {p : Prop} [Decidable p]
    {t : p → Result α} {e : ¬p → Result α} {post : α → Prop} {pre : Prop}
    (ht : ∀ hp, HoldsG (t hp) post pre)
    (he : ∀ hnp, HoldsG (e hnp) post pre) :
    HoldsG (if h : p then t h else e h) post pre := by
  by_cases hp : p
  · simpa [hp] using ht hp
  · simpa [hp] using he hp

private theorem holdsG_transport_sort {α : Sort _} {β : Type} {x y : α} {eq : y = x}
    {motive : α → Result β} {post : β → Prop} {pre : Prop} (h : HoldsG (motive x) post pre) :
    HoldsG (eq.ndrec_symm (motive := fun _z => Result β) (motive x)) post pre := by
  subst eq; exact h

private theorem holdsG_ndrec {α : Sort _} {β : Type} {x y : α} {eq : x = y}
    {motive : α → Result β} {post : β → Prop} {pre : Prop} (h : HoldsG (motive x) post pre) :
    HoldsG (eq.ndrec (motive := fun _z => Result β) (motive x)) post pre := by
  subst eq; exact h

private theorem holdsG_rec_const {α : Sort _} {β : Type} {x y : α} {eq : x = y}
    {act : Result β} {post : β → Prop} {pre : Prop} (h : HoldsG act post pre) :
    HoldsG (@Eq.rec α x (fun _ _ => Result β) act y eq) post pre := by
  subst eq; exact h

private theorem eq_rec_const {α : Sort _} {τ : Sort _} {a b : α} (h : a = b) (x : τ) :
    @Eq.rec α a (fun _ _ => τ) x b h = x := by
  subst h; rfl

private theorem eq_ndrec_const {α : Sort _} {τ : Sort _} {a b : α} (h : a = b) (x : τ) :
    @Eq.ndrec α a (fun _ => τ) x b h = x := by
  subst h; rfl

private theorem eq_ndrec_symm_const {α : Sort _} {τ : Sort _} {a b : α} (h : b = a) (x : τ) :
    @Eq.ndrec_symm α a (fun _ => τ) x b h = x := by
  subst h; rfl

private theorem slice_eq_deref {α : Type} (v : alloc.vec.Vec α) : v.slice = v.deref := by
  rw [Slice.eq_iff, alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val]

private theorem lift_named_call_cert_goodE {state after : FnLift} {input : LiftInput}
    {ins : beam.BeamInstr} {idx : Usize}
    (code : ∀ i ∈ input.m.code.val, LiftAdmit.Certified i)
    (insMem : ins ∈ input.m.code.val)
    (fits : state.blocks.val.length < 2 ^ 32)
    (hg : GoodE input.m state)
    (run : FnLift.lift_named_call state input ins.args.deref ins.opcode idx =
      ok (core.result.Result.Ok (), after)) :
    GoodE input.m after :=
  NarrowTryRecordBifSites.lift_named_call_goodE code fits hg run

/-- `FnLift.lift_receive` for `send` (`20`) preserves `GoodE` when the output block count fits in `U32`. -/
private theorem lift_receive_send_goodE {self after : FnLift} {input : LiftInput}
    {a : Slice beam.BeamArg} {idx : Usize}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (hg : GoodE input.m self)
    (afits : after.blocks.val.length < 2 ^ 32)
    (run : FnLift.lift_receive self input a 20#u16 idx = ok (.Ok (), after)) :
    GoodE input.m after := by
  unfold FnLift.lift_receive at run
  dsimp only at run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
  cases cf with
  | Break _ =>
    obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
    exact close_res_ok (heq ▸ hr1)
  | Continue val =>
    obtain ⟨r1, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf1, hcf1, run⟩ := (bind_eq_ok _ _ _).mp run
    cases cf1 with
    | Break _ =>
      obtain ⟨r2, hr2, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
      exact close_res_ok (heq ▸ hr2)
    | Continue val1 =>
      obtain ⟨⟨r2, s1⟩, hexc, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨cf2, hcf2, run⟩ := (bind_eq_ok _ _ _).mp run
      cases cf2 with
      | Break _ =>
        obtain ⟨r3, hr3, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
        exact close_res_ok (heq ▸ hr3)
      | Continue val2 =>
        have hexc' := (branch_continue_eq_ok hcf2) ▸ hexc
        obtain ⟨⟨d, s2⟩, hnv, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨s3, hemit, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨s4, hclob, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨_, back⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        have hlen4 : s4.blocks.val.length = ({ s4 with regs := back (some d) } : FnLift).blocks.val.length := rfl
        have hclobFields := (LiftFrame.clobber_x_fields hclob).1
        have hlen3 : s3.blocks.val.length = s4.blocks.val.length := by rw [hclobFields]
        have hlen2 : s2.blocks.val.length = s3.blocks.val.length := by
          cases val2 with
          | none =>
            obtain ⟨si, hsi, he⟩ := (bind_eq_ok _ _ _).mp hemit
            exact (NarrowTryOtherSites.emit_blocks_len s2 s3 si he).symm
          | some e =>
            obtain ⟨_, _, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
            obtain ⟨_, _, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
            simp only [lift, bind_ok] at hemit
            exact (NarrowTryOtherSites.emit_blocks_len s2 s3 _ hemit).symm
        have hlen1 : s1.blocks.val.length = s2.blocks.val.length := by
          unfold FnLift.new_val at hnv
          obtain ⟨_, _, hnv⟩ := (bind_eq_ok _ _ _).mp hnv
          obtain ⟨_, _, hnv⟩ := (bind_eq_ok _ _ _).mp hnv
          simp only [lift, bind_ok] at hnv
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hnv)
          rfl
        have hs1Fits : s1.blocks.val.length < 2 ^ 32 := by omega
        obtain ⟨hg1, hEdge1⟩ := (NarrowTryBsMatch.exc_edge_goodE_len code hexc').2 hs1Fits hg
        obtain ⟨hg2, hEdge2⟩ := NarrowTryCallEdges.new_val_goodE_edgeOk s1 _ val2 d s2 hg1 hEdge1 hnv
        have hg3 : GoodE input.m s3 := by
          cases val2 with
          | none =>
            obtain ⟨si, hsi, he⟩ := (bind_eq_ok _ _ _).mp hemit
            unfold ssa.lift.send_instr at hsi
            obtain rfl := Result.ok_injective hsi
            exact NarrowRawTryEdges.emit_goodE hg2 (fun _ h => by simp [ssa.verify.instr_edge] at h) he
          | some e =>
            obtain ⟨_, _, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
            obtain ⟨_, _, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
            simp only [lift, bind_ok] at hemit
            exact NarrowRawTryEdges.emit_goodE hg2 (fun raw hraw => by
              simp only [ssa.verify.instr_edge] at hraw
              exact hEdge2 raw (Result.ok_injective hraw)) hemit
        have hg4 : GoodE input.m s4 := NarrowTryCallEdges.clobber_x_goodE s3 hg3 s4 hclob
        exact NarrowTryCallEdges.goodE_of_fields hg4 rfl rfl rfl rfl

private theorem new_val_goodE {m : beam.BeamModule} {s s1 : FnLift} {ty : ssa.ValType} {v : ssa.ValId}
    (hg : GoodE m s) (h : FnLift.new_val s ty = ok (v, s1)) : GoodE m s1 := by
  unfold FnLift.new_val at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [lift, bind_ok] at h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact NarrowTryCallEdges.goodE_of_fields hg rfl rfl rfl rfl

private theorem terminate_blocks_len_eq (s s1 : FnLift) (term : ssa.SsaTerm)
    (h : FnLift.terminate s term = ok s1) : s.blocks.val.length = s1.blocks.val.length := by
  unfold FnLift.terminate at h
  simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at h
  obtain ⟨⟨bs, _⟩, htb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h
  have hlen : bs.val.length = s.blocks.slice.val.length := by
    cases hcur : s.cur with
    | none =>
      rw [hcur] at htb
      simp [ssa.lift.terminate_block] at htb
      rw [← htb.1]
    | some c =>
      rw [hcur] at htb
      unfold ssa.lift.terminate_block at htb
      simp only [lift, bind_ok] at htb
      obtain ⟨⟨_, _⟩, idx1, htb⟩ := (bind_eq_ok _ _ _).mp htb
      obtain ⟨⟨sb1, back1⟩, idx2, htb⟩ := (bind_eq_ok _ _ _).mp htb
      obtain ⟨h1, _⟩ := Prod.mk.inj (Result.ok_injective htb)
      unfold Slice.index_mut_usize at idx1 idx2
      obtain ⟨_, _, idx1⟩ := (bind_eq_ok _ _ _).mp idx1
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective idx1)
      obtain ⟨_, _, idx2⟩ := (bind_eq_ok _ _ _).mp idx2
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective idx2)
      rw [← h1]
      simp [Slice.set_val_eq]
  exact hlen.symm

private theorem new_block_blocks_len_le (s s1 : FnLift) {t : ssa.BlockId}
    (h : FnLift.new_block s = ok (t, s1)) : s.blocks.val.length ≤ s1.blocks.val.length := by
  unfold FnLift.new_block at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨bs, hp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rw [BeamcProofs.Ssa.push_ok _ _ _ hp, List.length_append]; omega

private theorem emit_notTry_goodE {m : beam.BeamModule} {self after : FnLift} {ins : ssa.SsaInstr}
    (hg : GoodE m self) (hnot : ¬ BeamcProofs.Top.NarrowHandlerEdge.IsTryEdgeInstr ins)
    (run : FnLift.emit self ins = ok after) : GoodE m after := by
  obtain ⟨hpend, hcur, hstk⟩ := hg
  unfold FnLift.emit at run
  cases hc : self.cur with
  | none => simp [hc] at run; subst run; exact ⟨hpend, hcur, hstk⟩
  | some c =>
    simp only [hc, lift, bind_ok] at run
    obtain ⟨⟨sb, back⟩, idxRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, hsb, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ idxRun
    obtain ⟨v, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    have hcast : (UScalar.cast .Usize c : Usize).val = c.val := BeamcProofs.Ssa.cast_usize c
    have hat : self.blocks.val[c.val]? = some sb := by
      have := List.getElem?_eq_getElem inside; rwa [← hsb, hcast] at this
    have hv : v.val = sb.instrs.val ++ [ins] := BeamcProofs.Ssa.push_ok _ _ _ pushed
    have hblocks : (self.blocks.set (UScalar.cast .Usize c) { sb with instrs := v }).val =
        self.blocks.val.set c.val { sb with instrs := v } := by
      rw [alloc.vec.Vec.set_val_eq, hcast]
    obtain ⟨row', hat', hunreach⟩ := hcur c hc
    have hrowEq : row' = sb := Option.some.inj (hat'.symm.trans hat)
    subst hrowEq
    refine ⟨?_, ?_, hstk⟩
    · intro k blk atK x hx raw htry hraw
      have liftTramp : ∀ r, NarrowRawTryEdges.TryTrampoline m self r →
          NarrowRawTryEdges.TryTrampoline m
            { self with blocks := self.blocks.set (UScalar.cast .Usize c) { row' with instrs := v } } r :=
        fun r hr => NarrowRawTryEdges.tryTrampoline_set_unreachable hr hat hunreach hblocks rfl rfl
      by_cases hkc : k = c.val
      · subst hkc
        have hlt : c.val < self.blocks.val.length := (List.getElem?_eq_some_iff.mp hat).1
        rw [hblocks, List.getElem?_set_self hlt] at atK
        obtain rfl := Option.some.inj atK
        change x ∈ v.val at hx; rw [hv] at hx
        rcases List.mem_append.mp hx with old | single
        · exact liftTramp raw (hpend c.val row' hat x old raw htry hraw)
        · obtain rfl := List.mem_singleton.mp single
          exact absurd htry hnot
      · rw [hblocks, List.getElem?_set_ne (Ne.symm hkc)] at atK
        exact liftTramp raw (hpend k blk atK x hx raw htry hraw)
    · intro c' hc'
      have hcc' : c' = c := Option.some.inj hc'.symm; rw [hcc']
      have hlt : c.val < self.blocks.val.length := (List.getElem?_eq_some_iff.mp hat).1
      exact ⟨{ row' with instrs := v }, by rw [hblocks, List.getElem?_set_self hlt], hunreach⟩

/-- `FnLift.lift_receive` for receive opcodes `21..26` preserves `GoodE` when the output block count
fits in `U32`. -/
private theorem lift_receive_recv_goodE {self after : FnLift} {input : LiftInput}
    {a : Slice beam.BeamArg} {op : U16} {idx : Usize}
    (hop : op = 21#u16 ∨ op = 22#u16 ∨ op = 23#u16 ∨ op = 24#u16 ∨ op = 25#u16 ∨ op = 26#u16)
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (hg : GoodE input.m self)
    (afits : after.blocks.val.length < 2 ^ 32)
    (run : FnLift.lift_receive self input a op idx = ok (.Ok (), after)) :
    GoodE input.m after := by
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl
  · -- 21: remove_message
    unfold FnLift.lift_receive at run; dsimp only at run
    obtain ⟨s1, hemit, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact NarrowRawTryEdges.emit_goodE hg (fun _ h => by simp [ssa.verify.instr_edge] at h) hemit
  · -- 22: timeout
    unfold FnLift.lift_receive at run; dsimp only at run
    obtain ⟨s1, hp, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact NarrowTryEdgesWalk.prim0_goodE self _ _ none (fun _ h => by simp at h) hg s1 hp
  · -- 23: loop_rec
    unfold FnLift.lift_receive at run; dsimp only at run
    obtain ⟨⟨msg, s1⟩, hnv1, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨has, s2⟩, hnv2, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨si, hsi, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨s3, hemit, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, s4⟩, hbr, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
    cases cf with
    | Break _ =>
      obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
      exact close_res_ok (heq ▸ hr1)
    | Continue _ =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨r1, s5⟩, hw, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨cf1, hcf1, run⟩ := (bind_eq_ok _ _ _).mp run
      cases cf1 with
      | Break _ =>
        obtain ⟨r2, hr2, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
        exact close_res_ok (heq ▸ hr2)
      | Continue _ =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        have hbr' := (branch_continue_eq_ok hcf) ▸ hbr
        have hw' := (branch_continue_eq_ok hcf1) ▸ hw
        have hg1 := new_val_goodE hg hnv1
        have hg2 := new_val_goodE hg1 hnv2
        unfold ssa.lift.receive_peek_instr at hsi
        obtain rfl := Result.ok_injective hsi
        have hg3 := NarrowRawTryEdges.emit_goodE hg2 (fun _ h => by simp [ssa.verify.instr_edge] at h) hemit
        have hg4 := (NarrowTryBsMatch.branch_on_goodE s3 input has _ idx hbr').2 (by
          have := NarrowTryBsMatch.write_blocks_len s4 s5 input _ msg idx hw'
          omega) hg3
        exact NarrowTryRuntimeSites.write_goodE s4 input _ msg idx hg4 (.Ok (), s5) hw'
  · -- 24: loop_rec_end
    unfold FnLift.lift_receive at run; dsimp only at run
    obtain ⟨s1, hp, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
    cases cf with
    | Break _ =>
      obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
      exact close_res_ok (heq ▸ hr1)
    | Continue val =>
      obtain ⟨t, args⟩ := val
      obtain ⟨s2, ht, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      have hg1 := NarrowTryEdgesWalk.prim0_goodE self _ _ none (fun _ h => by simp at h) hg s1 hp
      exact NarrowTryEdgesWalk.terminate_goodE s1 (.Jump t args) hg1 s2 ht
  · -- 25: wait
    unfold FnLift.lift_receive at run; dsimp only at run
    obtain ⟨si, hsi, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨s1, hemit, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
    cases cf with
    | Break _ =>
      obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
      exact close_res_ok (heq ▸ hr1)
    | Continue val =>
      obtain ⟨t, args⟩ := val
      obtain ⟨s2, ht, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      unfold ssa.lift.receive_wait_instr at hsi
      obtain rfl := Result.ok_injective hsi
      have hg1 := NarrowRawTryEdges.emit_goodE hg (fun _ h => by simp [ssa.verify.instr_edge] at h) hemit
      exact NarrowTryEdgesWalk.terminate_goodE s1 (.Jump t args) hg1 s2 ht
  · -- 26: wait_timeout
    unfold FnLift.lift_receive at run; dsimp only at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, s1⟩, hrd, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
    cases cf with
    | Break _ =>
      obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
      exact close_res_ok (heq ▸ hr1)
    | Continue val =>
      obtain ⟨⟨r1, s2⟩, hexc, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨cf1, hcf1, run⟩ := (bind_eq_ok _ _ _).mp run
      cases cf1 with
      | Break _ =>
        obtain ⟨r2, hr2, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
        exact close_res_ok (heq ▸ hr2)
      | Continue val1 =>
        have hexc' := (branch_continue_eq_ok hcf1) ▸ hexc
        have hrd' := (branch_continue_eq_ok hcf) ▸ hrd
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨s3, hp, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨cont1, s4⟩, hnb, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨si, hsi, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨s5, hemit, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨cf2, hcf2, run⟩ := (bind_eq_ok _ _ _).mp run
        cases cf2 with
        | Break _ =>
          obtain ⟨r3, hr3, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
          exact close_res_ok (heq ▸ hr3)
        | Continue val2 =>
          obtain ⟨t, args⟩ := val2
          obtain ⟨s6, ht, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          have hlen6 : s6.blocks.val.length < 2 ^ 32 := afits
          have hlen5 : s5.blocks.val.length = s6.blocks.val.length :=
            terminate_blocks_len_eq s5 s6 (.Jump t args) ht
          have hlen4 : s4.blocks.val.length = s5.blocks.val.length :=
            (NarrowTryOtherSites.emit_blocks_len s4 s5 si hemit).symm
          have hlen3 : s3.blocks.val.length ≤ s4.blocks.val.length :=
            new_block_blocks_len_le s3 s4 hnb
          have hlen2 : s2.blocks.val.length = s3.blocks.val.length :=
            (NarrowTryBsMatch.prim0_blocks_len s2 s3 _ _ _ hp).symm
          have hlen1 : s1.blocks.val.length ≤ s2.blocks.val.length :=
            (NarrowTryBsMatch.exc_edge_goodE_len code hexc').1
          have hg1 := (NarrowTryCallSites.read_goodE self input _ idx hg (.Ok val, s1) hrd').1
          obtain ⟨hg2, hEdge2⟩ := (NarrowTryBsMatch.exc_edge_goodE_len code hexc').2 (by omega) hg1
          have hg3 := NarrowTryEdgesWalk.prim0_goodE s2 _ _ val1
            (fun raw hraw => by cases val1 with | none => simp at hraw | some e => cases hraw; exact hEdge2 _ rfl)
            hg2 s3 hp
          have hg4 := (NarrowTryBsMatch.new_block_goodE_len s3 (by omega) hnb).2 hg3
          unfold ssa.lift.receive_wait_instr at hsi
          obtain rfl := Result.ok_injective hsi
          have hg5 := emit_notTry_goodE hg4 (by simp [BeamcProofs.Top.NarrowHandlerEdge.IsTryEdgeInstr]) hemit
          have hg6 := NarrowTryEdgesWalk.terminate_goodE s5 (.Jump t args) hg5 s6 ht
          obtain ⟨hnext, _, _, blk, hblk, hunreach⟩ := NarrowTryData.new_block_fresh s3 (by omega) hnb
          have hne_em : ∀ c, s4.cur = some c → c.val ≠ cont1.val := by
            intro c hc
            have hs4cur : s4.cur = s3.cur := by
              unfold FnLift.new_block at hnb
              simp only [lift, bind_ok] at hnb
              obtain ⟨_, _, hnb⟩ := (bind_eq_ok _ _ _).mp hnb
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hnb)
              rfl
            rw [hs4cur] at hc
            obtain ⟨b0, hb0, _⟩ := hg3.2.1 c hc
            have hlt0 := (List.getElem?_eq_some_iff.mp hb0).1
            omega
          have hblk5 : s5.blocks.val[cont1.val]? = some blk := by
            unfold FnLift.emit at hemit
            cases hc4 : s4.cur with
            | none => simp [hc4] at hemit; subst hemit; exact hblk
            | some c4 =>
              simp only [hc4, lift, bind_ok] at hemit
              obtain ⟨⟨sb4, _⟩, idx4, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
              obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ idx4
              obtain ⟨_, _, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
              obtain rfl := Result.ok_injective hemit
              have hc4ne : c4.val ≠ cont1.val := hne_em c4 hc4
              have hcast4 : (UScalar.cast .Usize c4 : Usize).val = c4.val := BeamcProofs.Ssa.cast_usize c4
              rw [alloc.vec.Vec.set_val_eq, hcast4, List.getElem?_set_ne hc4ne]
              exact hblk
          have hne_tr : ∀ c, s5.cur = some c → c.val ≠ cont1.val := by
            intro c hc
            have hcur5 : s5.cur = s4.cur := by
              unfold FnLift.emit at hemit
              cases hc4 : s4.cur with
              | none => simp [hc4] at hemit; subst hemit; exact hc4
              | some c4 =>
                simp only [hc4, lift, bind_ok] at hemit
                obtain ⟨⟨_, _⟩, _, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
                obtain ⟨_, _, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
                obtain rfl := Result.ok_injective hemit; rfl
            rw [hcur5] at hc
            exact hne_em c hc
          have hblk6 := NarrowTryData.terminate_preserves_other s5 (.Jump t args) ht hne_tr
          have hssa5 : s5.ssa_of = s4.ssa_of := by
            unfold FnLift.emit at hemit
            cases hc4 : s4.cur with
            | none => simp [hc4] at hemit; subst hemit; rfl
            | some c4 =>
              simp only [hc4, lift, bind_ok] at hemit
              obtain ⟨⟨_, _⟩, _, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
              obtain ⟨_, _, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
              obtain rfl := Result.ok_injective hemit; rfl
          have hlb5 : s5.label_block = s4.label_block := by
            unfold FnLift.emit at hemit
            cases hc4 : s4.cur with
            | none => simp [hc4] at hemit; subst hemit; rfl
            | some c4 =>
              simp only [hc4, lift, bind_ok] at hemit
              obtain ⟨⟨_, _⟩, _, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
              obtain ⟨_, _, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
              obtain rfl := Result.ok_injective hemit; rfl
          have hcur6 : NarrowRawTryEdges.CurUnreachable { s6 with cur := some cont1 } := by
            intro c hc
            have hce : c = cont1 := Option.some.inj hc.symm
            subst hce
            exact ⟨blk, by rw [hblk6]; exact hblk5, hunreach⟩
          exact ⟨hg6.1, hcur6, hg6.2.2⟩

private theorem lift_receive_goodE_at {self after : FnLift} {input : LiftInput}
    {a : Slice beam.BeamArg} {op : U16} {idx : Usize}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (hg : GoodE input.m self)
    (afits : after.blocks.val.length < 2 ^ 32)
    (run : FnLift.lift_receive self input a op idx = ok (.Ok (), after))
    (hop : op = 20#u16 ∨ op = 21#u16 ∨ op = 22#u16 ∨ op = 23#u16 ∨ op = 24#u16 ∨ op = 25#u16 ∨ op = 26#u16) :
    GoodE input.m after := by
  rcases hop with rfl | h
  · exact lift_receive_send_goodE code hg afits run
  · exact lift_receive_recv_goodE h code hg afits run

section
open Lean Meta Elab Tactic
/-- Unfold `FnLift.lift_instr`'s generated `U16` matcher into a linear `if`-chain (mirroring
`NarrowRowsBase.lean:816`), avoiding `split`'s quadratic `simp` blowup on 130 arms. -/
elab "expand_lift_instr_match" : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  unless target.isAppOf ``HoldsG do throwError "expected HoldsG goal"
  let #[_, action, _, _] := target.getAppArgs | throwError "bad HoldsG arity"
  let action ← whnfCore action
  let some matcher := action.getAppFn.constName? | throwError "expected matcher app"
  unless (``FnLift.lift_instr).isPrefixOf matcher && (← getMatcherInfo? matcher).isSome do
    throwError "expected lift_instr matcher, got {matcher}"
  let info ← getConstInfo matcher
  let some value := info.value? | throwError "missing opcode matcher value"
  let expanded := mkAppN
    (value.instantiateLevelParams info.levelParams action.getAppFn.constLevels!) action.getAppArgs
  let expanded ← whnfCore expanded
  let normalized ← goal.replaceTargetDefEq
    (mkAppN target.getAppFn (target.getAppArgs.set! 1 expanded))
  replaceMainGoal [normalized]
/-- Split `HoldsG` across the linear `dite` / `Eq.ndrec_symm` opcode chain without backtracking. -/
elab "split_lift_instr_dite" : tactic => withMainContext do
  let mut pending := #[← getMainGoal]
  let mut leaves : Array MVarId := #[]
  while !pending.isEmpty do
    let g := pending.back!
    pending := pending.pop
    let target := (← instantiateMVars (← g.getType)).consumeMData.headBeta
    if !target.isAppOf ``HoldsG then
      leaves := leaves.push g
      continue
    let action := (← whnfCore target.getAppArgs[1]!)
    if action.isAppOf ``dite then
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``holdsG_dite_simple)
      match gs with
      | [gt, ge] =>
        let (_, gt) ← gt.intro1
        let (_, ge) ← ge.intro1
        pending := pending.push ge |>.push gt
      | _ => leaves := leaves.push g
    else if action.isAppOf ``Eq.ndrec_symm then
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``holdsG_transport_sort)
      for sub in gs do pending := pending.push sub
    else if action.isAppOf ``Eq.ndrec then
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``holdsG_ndrec)
      for sub in gs do pending := pending.push sub
    else if action.isAppOf ``Eq.rec then
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``holdsG_rec_const)
      for sub in gs do pending := pending.push sub
    else
      leaves := leaves.push g
  replaceMainGoal leaves.toList

/-- Peel a single `do { let (r, s1) ← call; ... }` wrapper, returning `call`'s head constant. -/
elab "dispatch_lift_instr_leaf" : tactic => withMainContext do
  let g ← getMainGoal
  let target := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  unless target.isAppOf ``HoldsG do return
  let action := (← whnfCore target.getAppArgs[1]!).consumeMData.headBeta
  if action.isAppOf ``Eq.ndrec_symm || action.isAppOf ``Eq.ndrec || action.isAppOf ``Eq.rec then
    throwError "unstripped transport at leaf: {action.getAppFn} ({action.getAppNumArgs} args)"
  let s := toString action
  let has (sub : String) : Bool := (s.splitOn sub).length > 1
  if has "lift_metadata" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨⟨_r, _s1⟩, _hcall, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases _cf with
      | Continue _val =>
        obtain ⟨_, _hs1⟩ := Prod.mk.inj (Result.ok_injective hr)
        subst _hs1
        have h := (branch_continue_eq_ok _hcf) ▸ _hcall
        exact (NarrowTryData.lift_metadata _ _ _ _ _ (core.result.Result.Ok _, _s1) trivial h).2 hfa hg0
      | Break _residual =>
        obtain ⟨_r1, _hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (_heq ▸ _hr1))))
  else if has "lift_data" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨⟨_r, _s1⟩, _hcall, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases _cf with
      | Continue _val =>
        obtain ⟨_, _hs1⟩ := Prod.mk.inj (Result.ok_injective hr)
        subst _hs1
        have h := (branch_continue_eq_ok _hcf) ▸ _hcall
        exact (NarrowTryData.lift_data _ _ _ _ _ (core.result.Result.Ok _, _s1) hg0 h).2 hfa hg0
      | Break _residual =>
        obtain ⟨_r1, _hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (_heq ▸ _hr1))))
  else if has "lift_stack" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨⟨_r, _s1⟩, _hcall, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases _cf with
      | Continue _val =>
        obtain ⟨_, _hs1⟩ := Prod.mk.inj (Result.ok_injective hr)
        subst _hs1
        have h := (branch_continue_eq_ok _hcf) ▸ _hcall
        exact (NarrowTryAll.lift_stack_goodELen _ _ _ _ _ (by assumption)
          (core.result.Result.Ok _, _s1) trivial h _ rfl).2 hfa hg0
      | Break _residual =>
        obtain ⟨_r1, _hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (_heq ▸ _hr1))))
  else if has "lift_guard" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨⟨_r, _s1⟩, _hcall, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases _cf with
      | Continue _val =>
        obtain ⟨_, _hs1⟩ := Prod.mk.inj (Result.ok_injective hr)
        subst _hs1
        have h := (branch_continue_eq_ok _hcf) ▸ _hcall
        exact (NarrowTryBitstring.lift_guard _ _ _ _ _ (by assumption)
          (core.result.Result.Ok _, _s1) trivial h _ rfl).2 hfa hg0
      | Break _residual =>
        obtain ⟨_r1, _hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (_heq ▸ _hr1))))
  else if has "lift_exception" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨⟨_r, _s1⟩, _hcall, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases _cf with
      | Continue _val =>
        obtain ⟨_, _hs1⟩ := Prod.mk.inj (Result.ok_injective hr)
        subst _hs1
        have h := (branch_continue_eq_ok _hcf) ▸ _hcall
        exact (NarrowTryAll.lift_exception_goodELen _ _ _ _ _ (by assumption) (by assumption)
          (core.result.Result.Ok _, _s1) trivial h _ rfl).2 hfa hg0
      | Break _residual =>
        obtain ⟨_r1, _hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (_heq ▸ _hr1))))
  else if has "lift_runtime" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨⟨_r, _s1⟩, _hcall, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases _cf with
      | Continue _val =>
        obtain ⟨_, _hs1⟩ := Prod.mk.inj (Result.ok_injective hr)
        subst _hs1
        have h := (branch_continue_eq_ok _hcf) ▸ _hcall
        exact NarrowTryRuntimeSites.lift_runtime_goodE (by assumption) (by assumption) hg0 h
      | Break _residual =>
        obtain ⟨_r1, _hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (_heq ▸ _hr1))))
  else if has "lift_bitstring" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨⟨_r, _s1⟩, _hcall, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases _cf with
      | Continue _val =>
        obtain ⟨_, _hs1⟩ := Prod.mk.inj (Result.ok_injective hr)
        subst _hs1
        have h := (branch_continue_eq_ok _hcf) ▸ _hcall
        exact (NarrowTryBitstring.lift_bitstring _ _ _ _ _ (by assumption)
          (core.result.Result.Ok _, _s1) trivial h _ rfl).2 hfa hg0
      | Break _residual =>
        obtain ⟨_r1, _hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (_heq ▸ _hr1))))
  else if has "lift_map_or_record" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨⟨_r, _s1⟩, _hcall, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases _cf with
      | Continue _val =>
        obtain ⟨_, _hs1⟩ := Prod.mk.inj (Result.ok_injective hr)
        subst _hs1
        have h := (branch_continue_eq_ok _hcf) ▸ _hcall
        exact NarrowTryAll.lift_map_or_record_goodE' _ _ _ _ _ (by assumption) (by assumption) hg0 _s1 hfa h
      | Break _residual =>
        obtain ⟨_r1, _hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (_heq ▸ _hr1))))
  else if has "lift_apply_or_make_fun" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨⟨_r, _s1⟩, _hcall, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases _cf with
      | Continue _val =>
        obtain ⟨_, _hs1⟩ := Prod.mk.inj (Result.ok_injective hr)
        subst _hs1
        have h := (branch_continue_eq_ok _hcf) ▸ _hcall
        exact NarrowTryOtherSites.lift_apply_or_make_fun_goodE (by assumption) (by assumption) hg0 h
      | Break _residual =>
        obtain ⟨_r1, _hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (_heq ▸ _hr1))))
  else if has "lift_named_call" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨⟨_r, _s1⟩, _hcall, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases _cf with
      | Continue _val =>
        obtain ⟨_, _hs1⟩ := Prod.mk.inj (Result.ok_injective hr)
        subst _hs1
        have h := (branch_continue_eq_ok _hcf) ▸ _hcall
        exact lift_named_call_cert_goodE (by assumption) (by assumption) (by assumption) hg0 h
      | Break _residual =>
        obtain ⟨_r1, _hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (_heq ▸ _hr1))))
  else if has "lift_fun_call" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      exact NarrowTryCallSites.lift_fun_call_goodE (by assumption) (by assumption) hg0 hr)))
  else if has "lift_receive" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      first
        | exact absurd (LiftHandlerOrigin.op_of_bv (by assumption)) (by assumption)
        | (cases out with | mk out1 out2 =>
           try dsimp only at hs hfa hr
           subst hs
           try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
           try dsimp only at hr
           obtain ⟨⟨_r, _s1⟩, _hcall, hr⟩ := (bind_eq_ok _ _ _).mp hr
           obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
           cases _cf with
           | Continue _val =>
             obtain ⟨_, _hs1⟩ := Prod.mk.inj (Result.ok_injective hr)
             subst _hs1
             have h := (branch_continue_eq_ok _hcf) ▸ _hcall
             exact lift_receive_goodE_at (by assumption) hg0 hfa h (by
               have ho := LiftHandlerOrigin.op_of_bv (by assumption)
               first
                 | exact .inl ho
                 | exact .inr (.inl ho)
                 | exact .inr (.inr (.inl ho))
                 | exact .inr (.inr (.inr (.inl ho)))
                 | exact .inr (.inr (.inr (.inr (.inl ho))))
                 | exact .inr (.inr (.inr (.inr (.inr (.inl ho)))))
                 | exact .inr (.inr (.inr (.inr (.inr (.inr ho))))))
           | Break _residual =>
             obtain ⟨_r1, _hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
             obtain ⟨_heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
             exact close_res_ok (_heq ▸ _hr1)))))
  else if has "lift_float" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨⟨r, s1⟩, hfl, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨cf, hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases cf with
      | Continue _ =>
        obtain ⟨_, heq2⟩ := Prod.mk.inj (Result.ok_injective hr)
        subst heq2
        have g := lift_float_goodE _ _ _ _ _ rfl (by assumption) (r, s1) trivial hfl _ (branch_continue_eq_ok hcf)
        exact g.2 hfa hg0
      | Break res =>
        obtain ⟨r1, hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact (res_err_ne_ok (heq ▸ hr1) rfl).elim)))
  else if has "finish_raise" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨_b1, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      split at hr
      · obtain ⟨⟨r, s1⟩, hca, hr⟩ := (bind_eq_ok _ _ _).mp hr
        simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at hr
        obtain ⟨⟨b', o'⟩, hfr, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_, heq2⟩ := Prod.mk.inj (Result.ok_injective hr)
        have hfr' := slice_eq_deref _ ▸ hfr
        have g := (goodELen_trans (WorkerE.const_atom_g _ _ (r, s1) trivial hca)
          (FinishE.finish_raise s1 _ _ (b', o') hfr')).2 (by simpa [← heq2] using hfa) hg0
        dsimp only; rwa [← heq2]
      · obtain ⟨_, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
        cases Result.ok_injective hr)))
  else if has "finish_jump" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨_ba, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_i, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_r, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_cf, _hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases _cf with
      | Continue val =>
        obtain ⟨t, args⟩ := val
        simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at hr
        obtain ⟨⟨b', o'⟩, hfr, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_, heq2⟩ := Prod.mk.inj (Result.ok_injective hr)
        have g := (FinishE.finish_jump _ _ _ _ (slice_eq_deref _ ▸ hfr)).2
          (by simpa [← heq2] using hfa) hg0
        dsimp only; rwa [← heq2]
      | Break res =>
        obtain ⟨r1, hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (heq ▸ hr1))))
  else if has "finish_return" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨r, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨cf, hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases cf with
      | Continue val =>
        simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at hr
        obtain ⟨⟨b', o'⟩, hfr, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨_, heq2⟩ := Prod.mk.inj (Result.ok_injective hr)
        have g := (FinishE.finish_return _ _ (b', o') (slice_eq_deref _ ▸ hfr)).2
          (by simpa [← heq2] using hfa) hg0
        dsimp only; rwa [← heq2]
      | Break res =>
        obtain ⟨r1, hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (heq ▸ hr1))))
  else if has "FnLift.write" then
    evalTactic (← `(tactic| (
      intro out hg0 hr s hs hfa
      cases out with | mk out1 out2 =>
      try dsimp only at hs hfa hr
      subst hs
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      try dsimp only at hr
      obtain ⟨ba, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨⟨r, s1⟩, hread, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨cf, hcf, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases cf with
      | Continue val =>
        obtain ⟨ba1, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨⟨r1, s2⟩, hw, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨cf1, hcf1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        cases cf1 with
        | Continue _ =>
          obtain ⟨_, heq2⟩ := Prod.mk.inj (Result.ok_injective hr)
          have g1 := WorkerE.read _ _ ba _ rfl (r, s1) trivial hread
          have g2 := WorkerE.write s1 _ ba1 val _ rfl (r1, s2) trivial hw
          have g := (goodELen_trans g1 g2).2 (by simpa [heq2] using hfa) hg0
          dsimp only; rwa [← heq2]
        | Break res =>
          obtain ⟨r2, hr2, hr⟩ := (bind_eq_ok _ _ _).mp hr
          obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
          exact close_res_ok (heq ▸ hr2)
      | Break res =>
        obtain ⟨r1, hr1, hr⟩ := (bind_eq_ok _ _ _).mp hr
        obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
        exact close_res_ok (heq ▸ hr1))))
  else
    evalTactic (← `(tactic| (
      intro out _ hr s hs _
      try simp only [eq_rec_const, eq_ndrec_const, eq_ndrec_symm_const] at hr
      obtain ⟨_, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨_, _, hr⟩ := (bind_eq_ok _ _ _).mp hr
      obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective hr)
      cases (heq.trans hs))))
end

/-- `FnLift.lift_instr` preserves `GoodE` on any `Certified` module when `self.effs` satisfies
`EffsPushed` and both the input and output block counts fit in `U32`. -/
theorem lift_instr_goodE {self after : FnLift} {input : LiftInput} {idx b step : Usize}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (heffs : EffsPushed input.m self)
    (fits : self.blocks.val.length < 2 ^ 32)
    (afits : after.blocks.val.length < 2 ^ 32)
    (hg : GoodE input.m self)
    (run : FnLift.lift_instr self input idx b = ok (.Ok step, after)) :
    GoodE input.m after := by
  refine (show HoldsG (FnLift.lift_instr self input idx b)
      (fun out => ∀ s, out.1 = .Ok s → out.2.blocks.val.length < 2 ^ 32 → GoodE input.m out.2)
      (GoodE input.m self) from ?_) (.Ok step, after) hg run step rfl afits
  unfold FnLift.lift_instr
  refine holdsG_bind fun ins insAt => ?_
  have insMem : ins ∈ input.m.code.val := by
    obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ insAt
    exact List.getElem_mem inside
  expand_lift_instr_match
  split_lift_instr_dite
  all_goals dispatch_lift_instr_leaf

end BeamcProofs.Top.NarrowTryRun
