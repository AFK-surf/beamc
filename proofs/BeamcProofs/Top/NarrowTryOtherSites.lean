import BeamcProofs.Top.NarrowTryRuntimeSites
import BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth

/-!
# `GoodE` preservation across `read_list`, `read_record_fields`, `call_target`, and
`lift_apply_or_make_fun` (`NarrowTryOtherSites`)
-/

namespace BeamcProofs.Top.NarrowTryOtherSites

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.NarrowRawTryEdges (GoodE exc_edge_goodE)
open BeamcProofs.Top.NarrowTryEdgesOk (emit_none_goodE)
open BeamcProofs.Top.NarrowTryEdgesWalk (EdgeOk terminate_goodE finish_tail_call_goodE)
open BeamcProofs.Top.NarrowTryCallEdges (goodE_of_fields edgeOk_of_fields clobber_x_goodE
  emit_call_goodE new_val_goodE_edgeOk)
open BeamcProofs.Top.NarrowTryCallSites (const_atom_g_goodE read_goodE)
open BeamcProofs.Top.NarrowTryRuntimeSites (write_goodE)
open BeamcProofs.Top.NarrowRowsBase (HoldsN)

/-- `FnLift.emit` preserves `blocks.val.length`. -/
theorem emit_blocks_len (self after : FnLift) (ins : ssa.SsaInstr)
    (run : FnLift.emit self ins = ok after) :
    after.blocks.val.length = self.blocks.val.length := by
  unfold FnLift.emit at run
  cases hc : self.cur with
  | none => simp [hc] at run; rw [← run]
  | some c0 =>
    simp only [hc, lift, bind_ok] at run
    obtain ⟨⟨sb, back⟩, idxRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ idxRun
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    simp [alloc.vec.Vec.set_val_eq]

/-- `FnLift.read_list` preserves `GoodE` and `blocks.val.length`. -/
theorem read_list_goodE {m : beam.BeamModule} (self : FnLift) (input : LiftInput)
    (l : Slice beam.BeamArg) (idx : Usize) (hm : input.m = m) :
    HoldsN (FnLift.read_list self input l idx)
      (fun out => GoodE m out.2 ∧ out.2.blocks.val.length = self.blocks.val.length) (GoodE m self) := by
  rintro hg ⟨r, after⟩ run
  unfold FnLift.read_list FnLift.read_list_loop at run
  have hinv := LiftEmissionGrowth.post_loop
    (body := fun x => FnLift.read_list_loop.body input.atoms input.extra input.m input.mc input.lits
      l idx x.1 x.2.1 x.2.2)
    (invariant := fun x => GoodE m x.1 ∧ x.1.blocks.val.length = self.blocks.val.length)
    (property := fun out => GoodE m out.2 ∧ out.2.blocks.val.length = self.blocks.val.length)
    ⟨hg, rfl⟩ ?_ _ run
  · exact hinv
  · rintro ⟨x0, x1, x2⟩ ⟨hgx, hlenx⟩ out st
    dsimp only at hgx hlenx st
    unfold FnLift.read_list_loop.body at st
    dsimp only at st
    split at st
    · obtain ⟨ba, _, st⟩ := (bind_eq_ok _ _ _).mp st
      obtain ⟨⟨rx, s1⟩, readRun, st⟩ := (bind_eq_ok _ _ _).mp st
      have ⟨hg1, hlen1⟩ := read_goodE x0 input ba idx (hm ▸ hgx) (rx, s1) readRun
      rw [hm] at hg1
      cases rx with
      | Ok val =>
        simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at st
        obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
        obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
        obtain rfl := Result.ok_injective st
        exact ⟨hg1, hlen1.trans hlenx⟩
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at st
        subst st
        exact ⟨hg1, hlen1.trans hlenx⟩
    · obtain rfl := Result.ok_injective st
      exact ⟨hgx, hlenx⟩

/-- `FnLift.read_record_fields` preserves `GoodE` and `blocks.val.length`. -/
theorem read_record_fields_goodE {m : beam.BeamModule} (self : FnLift) (input : LiftInput)
    (entries : Slice beam.BeamArg) (size : Option U32) (args : alloc.vec.Vec ssa.ValId)
    (idx : Usize) (hm : input.m = m) :
    HoldsN (FnLift.read_record_fields self input entries size args idx)
      (fun out => GoodE m out.2.1 ∧ out.2.1.blocks.val.length = self.blocks.val.length) (GoodE m self) := by
  rintro hg ⟨r, after, args'⟩ run
  unfold FnLift.read_record_fields FnLift.read_record_fields_loop at run
  have hinv := LiftEmissionGrowth.post_loop
    (body := fun x => FnLift.read_record_fields_loop.body input.atoms input.extra input.m input.mc
      input.lits entries size idx x.1 x.2.1 x.2.2.1 x.2.2.2)
    (invariant := fun x => GoodE m x.1 ∧ x.1.blocks.val.length = self.blocks.val.length)
    (property := fun out => GoodE m out.2.1 ∧ out.2.1.blocks.val.length = self.blocks.val.length)
    ⟨hg, rfl⟩ ?_ _ run
  · exact hinv
  · rintro ⟨x0, x1, x2, x3⟩ ⟨hgx, hlenx⟩ out st
    dsimp only at hgx hlenx st
    unfold FnLift.read_record_fields_loop.body at st
    obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
    dsimp only at st
    split at st
    · obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
      obtain ⟨rk, _, st⟩ := (bind_eq_ok _ _ _).mp st
      cases rk with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at st
        subst st
        exact ⟨hgx, hlenx⟩
      | Ok _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at st
        obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
        obtain ⟨ba1, _, st⟩ := (bind_eq_ok _ _ _).mp st
        obtain ⟨⟨rx, s1⟩, readRun, st⟩ := (bind_eq_ok _ _ _).mp st
        have ⟨hg1, hlen1⟩ := read_goodE x0 input ba1 idx (hm ▸ hgx) (rx, s1) readRun
        rw [hm] at hg1
        cases rx with
        | Ok _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at st
          obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
          obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
          obtain rfl := Result.ok_injective st
          exact ⟨hg1, hlen1.trans hlenx⟩
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok] at st
          subst st
          exact ⟨hg1, hlen1.trans hlenx⟩
    · obtain rfl := Result.ok_injective st
      exact ⟨hgx, hlenx⟩

/-- `FnLift.call_target` preserves `GoodE` and `blocks.val.length`. -/
theorem call_target_goodE {m : beam.BeamModule} (self : FnLift) (callee : ssa.program.Callee) :
    HoldsN (FnLift.call_target self callee)
      (fun out => GoodE m out.2 ∧ out.2.blocks.val.length = self.blocks.val.length) (GoodE m self) := by
  rintro hg ⟨t, after⟩ run
  unfold FnLift.call_target at run
  cases callee with
  | Direct _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact ⟨hg, rfl⟩
  | Bif _ _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact ⟨hg, rfl⟩
  | Apply ma fa =>
    obtain ⟨⟨_, s1⟩, r1, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨hg1, hlen1⟩ := const_atom_g_goodE self ma hg (_, s1) r1
    obtain ⟨⟨_, s2⟩, r2, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨hg2, hlen2⟩ := const_atom_g_goodE s1 fa hg1 (_, s2) r2
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨hg2, hlen2.trans hlen1⟩

/-- `FnLift.lift_apply_or_make_fun` preserves `GoodE` on a `Certified` module. -/
theorem lift_apply_or_make_fun_goodE {state after : FnLift} {input : LiftInput}
    {a : Slice beam.BeamArg} {op : U16} {idx : Usize}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (fits : state.blocks.val.length < 2 ^ 32)
    (hg : GoodE input.m state)
    (run : FnLift.lift_apply_or_make_fun state input a op idx = ok (.Ok (), after)) :
    GoodE input.m after := by
  unfold FnLift.lift_apply_or_make_fun at run
  by_cases h112 : op = 112#u16
  · subst h112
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
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨r1, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r1 with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at run
      | Ok val1 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨r2, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases r2 with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok] at run
        | Ok val2 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
          obtain ⟨⟨r3, s1⟩, excRun, run⟩ := (bind_eq_ok _ _ _).mp run
          cases r3 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_ok] at run
          | Ok val3 =>
            obtain ⟨hg1, hEdge1⟩ := exc_edge_goodE code fits hg excRun
            simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
            obtain ⟨⟨d, s2⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨hg2, hEdge2⟩ := new_val_goodE_edgeOk s1 ssa.ValType.Term val3 d s2 hg1 hEdge1 valRun
            obtain ⟨s3, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
            have hg3 := NarrowRawTryEdges.emit_goodE hg2 (fun raw hraw => by
              dsimp only [ssa.verify.instr_edge] at hraw
              exact hEdge2 raw (Result.ok_injective hraw)) emitRun
            obtain ⟨s4, clobRun, run⟩ := (bind_eq_ok _ _ _).mp run
            have hg4 := clobber_x_goodE s3 hg3 s4 clobRun
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
            exact goodE_of_fields hg4 rfl rfl rfl rfl
  · by_cases h113 : op = 113#u16
    · subst h113
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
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
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
          obtain ⟨r1, _, run⟩ := (bind_eq_ok _ _ _).mp run
          cases r1 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_ok] at run
          | Ok val1 =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨r2, _, run⟩ := (bind_eq_ok _ _ _).mp run
            cases r2 with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from, bind_ok] at run
            | Ok val2 =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
              obtain ⟨s1, tRun, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
              exact terminate_goodE state (ssa.SsaTerm.TailCallApply val1 val2 val) hg s1 tRun
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        simp at run
    · by_cases h171 : op = 171#u16
      · subst h171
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
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨r1, s1⟩, rlRun, run⟩ := (bind_eq_ok _ _ _).mp run
          cases r1 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_ok] at run
          | Ok val1 =>
            obtain ⟨hg1, _⟩ := read_list_goodE state input _ idx rfl hg (core.result.Result.Ok val1, s1) rlRun
            simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            split at run
            · obtain ⟨⟨d, s2⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨hg2, _⟩ := new_val_goodE_edgeOk s1 ssa.ValType.Term none d s2 hg1 (NarrowTryEdgesWalk.edgeOk_none _ _) valRun
              obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨s3, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
              have noEdge : ssa.verify.instr_edge si = ok none := by
                unfold ssa.lift.make_fun_instr at siRun
                obtain rfl := Result.ok_injective siRun
                rfl
              have hg3 := emit_none_goodE s2 si noEdge hg2 s3 emitRun
              obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨⟨r2, s4⟩, wRun, run⟩ := (bind_eq_ok _ _ _).mp run
              have hg4 := write_goodE s3 input _ d idx hg3 (r2, s4) wRun
              cases r2 with
              | Err _ =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from, bind_ok] at run
              | Ok _ =>
                simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
                subst run
                exact hg4
            · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
              simp at run
      · split at run <;> try contradiction
        simp at run

end BeamcProofs.Top.NarrowTryOtherSites
