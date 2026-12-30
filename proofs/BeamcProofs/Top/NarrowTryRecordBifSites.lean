import BeamcProofs.Top.NarrowTryOtherSites

/-!
# `GoodE` preservation across `lift_update_record`, `lift_bif`, and `lift_named_call`
(`NarrowTryRecordBifSites`)
-/

namespace BeamcProofs.Top.NarrowTryRecordBifSites

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.NarrowRawTryEdges (TryTrampoline GoodE emit_goodE exc_edge_goodE)
open BeamcProofs.Top.NarrowTryEdgesOk (emit_none_goodE)
open BeamcProofs.Top.NarrowTryEdgesWalk (EdgeOk edgeOk_none fail_edge_zero_edgeOk
  finish_tail_call_goodE)
open BeamcProofs.Top.NarrowTryCallEdges (goodE_of_fields edgeOk_of_fields clobber_x_goodE
  emit_call_goodE new_val_goodE_edgeOk)
open BeamcProofs.Top.NarrowTryCallSites (read_goodE)
open BeamcProofs.Top.NarrowTryRuntimeSites (write_goodE)
open BeamcProofs.Top.NarrowTryOtherSites (read_list_goodE read_record_fields_goodE call_target_goodE)

/-- `v.slice` equals `v.deref` (for rewriting `finish_tail_call`). -/
private theorem vec_slice_eq_deref {α : Type} (v : alloc.vec.Vec α) : v.slice = v.deref :=
  Eq.symm (by
    apply Slice.ext
    show (Slice.from v.val v.property).val = v.slice.val
    rw [Slice.from_val]
    rfl)

/-- `ssa.lift.bif_instr` preserves the `exc` edge (when `arithmetic` is `some`, `exc` is `none`). -/
private theorem bif_instr_edge {d : ssa.ValId} {mod_atom fun_atom : U32}
    {args : alloc.vec.Vec ssa.ValId} {exc : Option ssa.BlockId}
    {arith : Option ssa.lift.ArithmeticOp} {ins : ssa.SsaInstr}
    (hexc : arith.isSome → exc = none)
    (run : ssa.lift.bif_instr d mod_atom fun_atom args exc arith = ok ins) :
    ssa.verify.instr_edge ins = ok exc := by
  unfold ssa.lift.bif_instr at run
  cases arith with
  | none =>
    dsimp only at run
    obtain rfl := Result.ok_injective run
    rfl
  | some a =>
    have hnone : exc = none := hexc rfl
    subst hnone
    cases a <;> (
      dsimp only at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      rfl)

/-- `FnLift.lift_update_record` preserves `GoodE` on a `Certified` module. -/
theorem lift_update_record_goodE {state after : FnLift} {input : LiftInput}
    {a : Slice beam.BeamArg} {idx : Usize}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (fits : state.blocks.val.length < 2 ^ 32)
    (hg : GoodE input.m state)
    (run : FnLift.lift_update_record state input a idx = ok (.Ok (), after)) :
    GoodE input.m after := by
  unfold FnLift.lift_update_record at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  split at run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _⟩ := Prod.mk.inj (Result.ok_injective run)
    contradiction
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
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
      obtain ⟨⟨r1, s2, ret1⟩, rrRun, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r1 with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at run
      | Ok val1 =>
        obtain ⟨hg2, hlen2⟩ :=
          read_record_fields_goodE s1 input _ _ _ idx rfl hg1 (core.result.Result.Ok val1, s2, ret1) rrRun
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
          obtain ⟨⟨d, s4⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨hg4, hEdge4⟩ := new_val_goodE_edgeOk s3 ssa.ValType.Term val2 d s4 hg3 hEdge3 valRun
          obtain ⟨si, _, run⟩ := (bind_eq_ok _ _ _).mp run
          cases si <;> try (obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run; simp at run)
          case Prim dsts op args _ =>
            dsimp only at run
            obtain ⟨s5, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
            have hg5 := emit_goodE hg4 (fun raw hraw => by
              dsimp only [ssa.verify.instr_edge] at hraw
              exact hEdge4 raw (Result.ok_injective hraw)) emitRun
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨⟨r3, s6⟩, wRun, run⟩ := (bind_eq_ok _ _ _).mp run
            have hg6 := write_goodE s5 input _ d idx hg5 (r3, s6) wRun
            cases r3 with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from, bind_ok] at run
            | Ok _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
              subst run
              exact hg6

/-- `FnLift.lift_bif` preserves `GoodE` when `fail1` is a zero label or `none`. -/
theorem lift_bif_goodE {state after : FnLift} {input : LiftInput}
    {fail1 «bif» dst : beam.BeamArg} {args_a : Slice beam.BeamArg} {idx : Usize}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (fits : state.blocks.val.length < 2 ^ 32)
    (hfail : ∀ l, fail1 = .Label l → l = 0#u32)
    (hg : GoodE input.m state)
    (run : FnLift.lift_bif state input fail1 «bif» args_a dst idx = ok (.Ok (), after)) :
    GoodE input.m after := by
  unfold FnLift.lift_bif at run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok] at run
  | Ok val =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨r1, s1⟩, rlRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r1 with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok] at run
    | Ok val1 =>
      obtain ⟨hg1, hlen1⟩ := read_list_goodE state input args_a idx rfl hg (core.result.Result.Ok val1, s1) rlRun
      simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
      split at run
      · obtain ⟨⟨d, s2⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨hg2, _⟩ := new_val_goodE_edgeOk s1 ssa.ValType.Term none d s2 hg1 (edgeOk_none _ _) valRun
        obtain ⟨⟨s3, arith⟩, aRun, run⟩ := (bind_eq_ok _ _ _).mp run
        have hg3 : GoodE input.m s3 := by
          split at aRun
          · obtain ⟨_, _, aRun⟩ := (bind_eq_ok _ _ _).mp aRun
            split at aRun
            · obtain ⟨_, _, aRun⟩ := (bind_eq_ok _ _ _).mp aRun
              obtain ⟨_, _, aRun⟩ := (bind_eq_ok _ _ _).mp aRun
              obtain ⟨_, _, aRun⟩ := (bind_eq_ok _ _ _).mp aRun
              obtain ⟨_, _, aRun⟩ := (bind_eq_ok _ _ _).mp aRun
              split at aRun
              · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective aRun); exact hg2
              · obtain ⟨_, _, aRun⟩ := (bind_eq_ok _ _ _).mp aRun
                split at aRun
                · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective aRun); exact hg2
                · obtain ⟨_, _, aRun⟩ := (bind_eq_ok _ _ _).mp aRun
                  obtain ⟨_, _, aRun⟩ := (bind_eq_ok _ _ _).mp aRun
                  obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective aRun); exact hg2
            · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective aRun); exact hg2
          · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective aRun); exact hg2
        obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨s4, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
        have hg4 := emit_none_goodE s3 si (bif_instr_edge (fun _ => rfl) siRun) hg3 s4 emitRun
        exact write_goodE s4 input dst d idx hg4 _ run
      · obtain ⟨⟨r2, s2⟩, feRun, run⟩ := (bind_eq_ok _ _ _).mp run
        cases r2 with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok] at run
        | Ok val2 =>
          obtain ⟨hg2, hEdge2⟩ := fail_edge_zero_edgeOk code (by rw [hlen1]; exact fits) hfail hg1 feRun
          simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
          obtain ⟨⟨d, s3⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨hg3, hEdge3⟩ := new_val_goodE_edgeOk s2 ssa.ValType.Term val2 d s3 hg2 hEdge2 valRun
          obtain ⟨⟨s4, arith⟩, aRun, run⟩ := (bind_eq_ok _ _ _).mp run
          have ⟨hg4, hEdge4, hArith⟩ : GoodE input.m s4 ∧ EdgeOk input.m s4 val2 ∧ (arith.isSome → val2 = none) := by
            split at aRun
            · split at aRun
              · obtain ⟨_, _, aRun⟩ := (bind_eq_ok _ _ _).mp aRun
                split at aRun
                · obtain ⟨_, _, aRun⟩ := (bind_eq_ok _ _ _).mp aRun
                  obtain ⟨_, _, aRun⟩ := (bind_eq_ok _ _ _).mp aRun
                  obtain ⟨_, _, aRun⟩ := (bind_eq_ok _ _ _).mp aRun
                  obtain ⟨_, _, aRun⟩ := (bind_eq_ok _ _ _).mp aRun
                  split at aRun
                  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective aRun)
                    exact ⟨hg3, hEdge3, fun _ => by simpa [core.option.Option.is_none] using ‹_›⟩
                  · obtain ⟨_, _, aRun⟩ := (bind_eq_ok _ _ _).mp aRun
                    split at aRun
                    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective aRun)
                      exact ⟨hg3, hEdge3, fun _ => by simpa [core.option.Option.is_none] using ‹_›⟩
                    · obtain ⟨_, _, aRun⟩ := (bind_eq_ok _ _ _).mp aRun
                      obtain ⟨_, _, aRun⟩ := (bind_eq_ok _ _ _).mp aRun
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective aRun)
                      exact ⟨hg3, hEdge3, fun _ => by simpa [core.option.Option.is_none] using ‹_›⟩
                · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective aRun)
                  exact ⟨hg3, hEdge3, by simp⟩
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective aRun)
                exact ⟨hg3, hEdge3, by simp⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective aRun)
              exact ⟨hg3, hEdge3, by simp⟩
          obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨s5, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
          have hg5 := emit_goodE hg4 (fun raw hraw => by
            rw [bif_instr_edge hArith siRun] at hraw
            exact hEdge4 raw (Result.ok_injective hraw)) emitRun
          exact write_goodE s5 input dst d idx hg5 _ run

/-- `FnLift.lift_named_call` preserves `GoodE` on a `Certified` module when its fail argument
(for BIF opcodes) is a zero label or non-label. -/
theorem lift_named_call_goodE {state after : FnLift} {input : LiftInput}
    {a : Slice beam.BeamArg} {op : U16} {idx : Usize}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (fits : state.blocks.val.length < 2 ^ 32)
    (hfail : (op = 10#u16 ∨ op = 11#u16 ∨ op = 185#u16 ∨
              op = 124#u16 ∨ op = 125#u16 ∨ op = 152#u16) →
             ∀ l, a.val[0]? = some (.Label l) → l = 0#u32)
    (hg : GoodE input.m state)
    (run : FnLift.lift_named_call state input a op idx = ok (.Ok (), after)) :
    GoodE input.m after := by
  unfold FnLift.lift_named_call at run
  by_cases h4 : op = 4#u16
  · subst h4
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok] at run
    | Ok val =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨r1, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r1 with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at run
      | Ok val1 =>
        simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        obtain ⟨⟨r2, s1⟩, excRun, run⟩ := (bind_eq_ok _ _ _).mp run
        cases r2 with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok] at run
        | Ok val2 =>
          obtain ⟨hg1, hEdge1⟩ := exc_edge_goodE code fits hg excRun
          simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
          obtain ⟨⟨d, s2⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨hg2, hEdge2⟩ := new_val_goodE_edgeOk s1 ssa.ValType.Term val2 d s2 hg1 hEdge1 valRun
          obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨s3, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
          have hg3 := emit_call_goodE s2 d _ val1 val2 si hEdge2 siRun hg2 s3 emitRun
          obtain ⟨s4, clobRun, run⟩ := (bind_eq_ok _ _ _).mp run
          have hg4 := clobber_x_goodE s3 hg3 s4 clobRun
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact goodE_of_fields hg4 rfl rfl rfl rfl
  · by_cases h5 : op = 5#u16 ∨ op = 6#u16
    · rcases h5 with rfl | rfl <;>
      (obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
       split at run
       · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
         obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
         obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
         obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
         obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
         obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
         cases r with
         | Err _ =>
           simp [core.result.Result.Insts.CoreOpsTry.branch,
             core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
             core.convert.FromSame.from, bind_ok] at run
         | Ok val =>
           simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
           obtain ⟨r1, _, run⟩ := (bind_eq_ok _ _ _).mp run
           cases r1 with
           | Err _ =>
             simp [core.result.Result.Insts.CoreOpsTry.branch,
               core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
               core.convert.FromSame.from, bind_ok] at run
           | Ok val1 =>
             simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
             simp only [lift, bind_ok] at run
             obtain ⟨⟨s1, o⟩, tcRun, run⟩ := (bind_eq_ok _ _ _).mp run
             obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
             rw [vec_slice_eq_deref] at tcRun
             exact finish_tail_call_goodE state _ _ (s1, o) hg tcRun
       · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run; simp at run)
    · by_cases h7 : op = 7#u16
      · subst h7
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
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
            obtain ⟨⟨d, s2⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨hg2, hEdge2⟩ := new_val_goodE_edgeOk s1 ssa.ValType.Term val1 d s2 hg1 hEdge1 valRun
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨c, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨⟨t, s3⟩, ctRun, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨hg3, _⟩ := call_target_goodE s2 c hg2 (t, s3) ctRun
            have hEdge3 : EdgeOk input.m s3 val1 := by
              unfold FnLift.call_target at ctRun
              cases c with
              | Direct _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective ctRun); exact hEdge2
              | Bif _ _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective ctRun); exact hEdge2
              | Apply _ _ =>
                obtain ⟨⟨_, s2'⟩, ca1, ctRun⟩ := (bind_eq_ok _ _ _).mp ctRun
                obtain ⟨⟨_, s2''⟩, ca2, ctRun⟩ := (bind_eq_ok _ _ _).mp ctRun
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective ctRun)
                have hca : ∀ (x y : FnLift) atom dst' e,
                    GoodE input.m x → TryTrampoline input.m x e →
                    FnLift.const_atom_g x atom = ok (dst', y) →
                    TryTrampoline input.m y e := by
                  intro x y atom dst' e hgx htr rca
                  obtain ⟨tr, dst, args, b, lab, hp, hlb, hdst, hne, htramp, hpar, hins, hterm⟩ := htr
                  unfold FnLift.const_atom_g FnLift.emit_constant at rca
                  obtain ⟨⟨_, x1⟩, nv, rca⟩ := (bind_eq_ok _ _ _).mp rca
                  have ⟨hb1, hs1, hc1, hlb1⟩ : x1.blocks = x.blocks ∧ x1.ssa_of = x.ssa_of ∧ x1.cur = x.cur ∧
                      x1.label_block = x.label_block := by
                    unfold FnLift.new_val at nv
                    obtain ⟨_, _, nv⟩ := (bind_eq_ok _ _ _).mp nv
                    obtain ⟨_, _, nv⟩ := (bind_eq_ok _ _ _).mp nv
                    simp only [lift, bind_ok] at nv
                    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective nv)
                    exact ⟨rfl, rfl, rfl, rfl⟩
                  obtain ⟨_, _, rca⟩ := (bind_eq_ok _ _ _).mp rca
                  obtain ⟨x2, em, rca⟩ := (bind_eq_ok _ _ _).mp rca
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rca)
                  refine ⟨tr, dst, args, b, lab, hp, ?_, ?_, hne, ?_, hpar, hins, hterm⟩
                  · unfold FnLift.emit at em
                    cases hc : x1.cur with
                    | none =>
                      simp [hc] at em
                      simpa only [LiftHandlerAnalysis.LabelBlock, ← em, hlb1] using hlb
                    | some c0 =>
                      simp only [hc, lift, bind_ok] at em
                      obtain ⟨⟨_, _⟩, idxR, em⟩ := (bind_eq_ok _ _ _).mp em
                      obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ idxR
                      obtain ⟨_, _, em⟩ := (bind_eq_ok _ _ _).mp em
                      obtain rfl := Result.ok_injective em
                      simpa only [LiftHandlerAnalysis.LabelBlock, hlb1] using hlb
                  · unfold FnLift.emit at em
                    cases hc : x1.cur with
                    | none => simp [hc] at em; rw [← em, hs1]; exact hdst
                    | some c0 =>
                      simp only [hc, lift, bind_ok] at em
                      obtain ⟨⟨_, _⟩, idxR, em⟩ := (bind_eq_ok _ _ _).mp em
                      obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ idxR
                      obtain ⟨_, _, em⟩ := (bind_eq_ok _ _ _).mp em
                      obtain rfl := Result.ok_injective em
                      rw [hs1]; exact hdst
                  · unfold FnLift.emit at em
                    cases hc : x1.cur with
                    | none => simp [hc] at em; rw [← em, hb1]; exact htramp
                    | some c0 =>
                      simp only [hc, lift, bind_ok] at em
                      obtain ⟨⟨sb, _⟩, idxR, em⟩ := (bind_eq_ok _ _ _).mp em
                      obtain ⟨inside, hsb, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ idxR
                      obtain ⟨_, _, em⟩ := (bind_eq_ok _ _ _).mp em
                      obtain rfl := Result.ok_injective em
                      change (x1.blocks.set _ _).val[e.val]? = some tr
                      rw [alloc.vec.Vec.set_val_eq]
                      by_cases hkc : e.val = (UScalar.cast .Usize c0).val
                      · obtain ⟨blk0, hblk0, hcurU⟩ := hgx.2.1 c0 (hc1.symm.trans hc)
                        have hcv : (UScalar.cast .Usize c0).val = c0.val := by scalar_tac
                        rw [hcv] at hkc
                        rw [hkc] at htramp
                        rw [htramp] at hblk0
                        obtain rfl := Option.some.inj hblk0
                        rw [hterm] at hcurU
                        nomatch hcurU
                      · rw [List.getElem?_set_ne (Ne.symm hkc), hb1]; exact htramp
                exact fun e he => by
                  have hca_g : ∀ (x y : FnLift) atom dst',
                      GoodE input.m x → FnLift.const_atom_g x atom = ok (dst', y) → GoodE input.m y :=
                    fun x y atom dst' hgx rca =>
                      (BeamcProofs.Top.NarrowTryCallSites.const_atom_g_goodE x atom hgx (dst', y) rca).1
                  exact hca s2' s2'' _ _ e (hca_g s2 s2' _ _ hg2 ca1)
                    (hca s2 s2' _ _ e hg2 (hEdge2 e he) ca1) ca2
            obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨s4, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
            have hg4 := emit_call_goodE s3 d t val val1 si hEdge3 siRun hg3 s4 emitRun
            obtain ⟨s5, clobRun, run⟩ := (bind_eq_ok _ _ _).mp run
            have hg5 := clobber_x_goodE s4 hg4 s5 clobRun
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
            exact goodE_of_fields hg5 rfl rfl rfl rfl
      · by_cases h8 : op = 8#u16 ∨ op = 78#u16
        · rcases h8 with rfl | rfl <;>
          (obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
           split at run
           · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
             obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
             obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
             obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
             cases r with
             | Err _ =>
               simp [core.result.Result.Insts.CoreOpsTry.branch,
                 core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                 core.convert.FromSame.from, bind_ok] at run
             | Ok val =>
               simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
               obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
               obtain ⟨c, _, run⟩ := (bind_eq_ok _ _ _).mp run
               obtain ⟨⟨t, s1⟩, ctRun, run⟩ := (bind_eq_ok _ _ _).mp run
               obtain ⟨hg1, _⟩ := call_target_goodE state c hg (t, s1) ctRun
               simp only [lift, bind_ok] at run
               obtain ⟨⟨s2, o⟩, tcRun, run⟩ := (bind_eq_ok _ _ _).mp run
               obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
               rw [vec_slice_eq_deref] at tcRun
               exact finish_tail_call_goodE s1 _ _ (s2, o) hg1 tcRun
           · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run; simp at run)
        · by_cases h9 : op = 9#u16
          · subst h9
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
            cases r with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from, bind_ok] at run
            | Ok val =>
              rcases val with ⟨ma, fa⟩
              simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
              obtain ⟨⟨d, s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨hg1, _⟩ := new_val_goodE_edgeOk state ssa.ValType.Term none d s1 hg (edgeOk_none _ _) valRun
              obtain ⟨s2, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
              have hg2 := emit_none_goodE s1 _ rfl hg1 s2 emitRun
              obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨⟨r1, s3⟩, wRun, run⟩ := (bind_eq_ok _ _ _).mp run
              have hg3 := write_goodE s2 input _ d idx hg2 (r1, s3) wRun
              cases r1 with
              | Err _ =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from, bind_ok] at run
              | Ok _ =>
                simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
                subst run
                exact hg3
          · by_cases hBif3 : op = 10#u16 ∨ op = 11#u16 ∨ op = 185#u16
            · rcases hBif3 with rfl | rfl | rfl <;>
              (obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
               obtain ⟨ba, idxBa, run⟩ := (bind_eq_ok _ _ _).mp run
               obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
               obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
               obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
               obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
               obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
               obtain ⟨⟨r, s1⟩, bifRun, run⟩ := (bind_eq_ok _ _ _).mp run
               cases r with
               | Err _ =>
                 simp [core.result.Result.Insts.CoreOpsTry.branch,
                   core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                   core.convert.FromSame.from, bind_ok] at run
               | Ok _ =>
                 have baAt : a.val[0]? = some ba := by
                   obtain ⟨ins, hba⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ idxBa
                   simpa [hba] using List.getElem?_eq_getElem ins
                 have hg1 := lift_bif_goodE code fits (fun l hl => hfail (by simp_all) l (hl ▸ baAt)) hg bifRun
                 simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
                 subst run
                 exact hg1)
            · by_cases hBif4 : op = 124#u16 ∨ op = 125#u16 ∨ op = 152#u16
              · rcases hBif4 with rfl | rfl | rfl <;>
                (obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
                 obtain ⟨ba, idxBa, run⟩ := (bind_eq_ok _ _ _).mp run
                 obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
                 obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
                 obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
                 obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
                 obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
                 obtain ⟨⟨r, s1⟩, bifRun, run⟩ := (bind_eq_ok _ _ _).mp run
                 cases r with
                 | Err _ =>
                   simp [core.result.Result.Insts.CoreOpsTry.branch,
                     core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                     core.convert.FromSame.from, bind_ok] at run
                 | Ok _ =>
                   have baAt : a.val[0]? = some ba := by
                     obtain ⟨ins, hba⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ idxBa
                     simpa [hba] using List.getElem?_eq_getElem ins
                   have hg1 := lift_bif_goodE code fits (fun l hl => hfail (by simp_all) l (hl ▸ baAt)) hg bifRun
                   simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
                   subst run
                   exact hg1)
              · split at run <;> try contradiction
                simp at run

end BeamcProofs.Top.NarrowTryRecordBifSites
