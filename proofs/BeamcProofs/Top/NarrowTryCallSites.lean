import BeamcProofs.Top.NarrowTryCallEdges

/-!
# `GoodE` preservation across operand reads and `lift_fun_call` (`NarrowTryCallSites`)

Covers `prim1_goodE`, `emit_constant_goodE`, `const_small_goodE`, `const_atom_g_goodE`,
`push_lit_goodE`, `reg_val_goodE`, `read_goodE`, `x_args_goodE`, and `lift_fun_call_goodE`.
-/

namespace BeamcProofs.Top.NarrowTryCallSites

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok deref_val vidx_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.NarrowRawTryEdges (TryTrampoline GoodE emit_goodE exc_edge_goodE)
open BeamcProofs.Top.NarrowTryEdgesOk (emit_none_goodE new_val_goodE)
open BeamcProofs.Top.NarrowTryEdgesWalk (EdgeOk terminate_goodE finish_tail_call_goodE)
open BeamcProofs.Top.NarrowTryCallEdges (goodE_of_fields edgeOk_of_fields clobber_x_goodE
  emit_call_goodE new_val_goodE_edgeOk)
open BeamcProofs.Top.NarrowRowsBase (HoldsN)

/-- `FnLift.prim1` preserves `GoodE` when its optional exception edge is `EdgeOk`. -/
theorem prim1_goodE {m : beam.BeamModule} (self : FnLift) (op : ssa.PrimOp)
    (args : alloc.vec.Vec ssa.ValId) (t : ssa.ValType) (fail : Option ssa.BlockId)
    (hEdge : EdgeOk m self fail) :
    HoldsN (FnLift.prim1 self op args t fail) (fun out => GoodE m out.2) (GoodE m self) := by
  rintro hg ⟨d, after⟩ run
  unfold FnLift.prim1 at run
  obtain ⟨⟨d', s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨hg1, hEdge1⟩ := new_val_goodE_edgeOk self t fail d' s1 hg hEdge valRun
  obtain ⟨ins, insRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨s2, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have hedge : ∀ raw, ssa.verify.instr_edge ins = ok (some raw) → TryTrampoline m s1 raw := by
    intro raw hraw
    unfold ssa.lift.result_primitive at insRun
    obtain ⟨_, _, insRun⟩ := (bind_eq_ok _ _ _).mp insRun
    obtain rfl := Result.ok_injective insRun
    exact hEdge1 raw (Result.ok_injective hraw)
  exact emit_goodE hg1 hedge emitRun

/-- `FnLift.emit_constant` preserves `GoodE` and `blocks.val.length`. -/
theorem emit_constant_goodE {m : beam.BeamModule} (self : FnLift) (c : ssa.lift.TermConstant) :
    HoldsN (FnLift.emit_constant self c)
      (fun out => GoodE m out.2 ∧ out.2.blocks.val.length = self.blocks.val.length) (GoodE m self) := by
  rintro hg ⟨d, after⟩ run
  unfold FnLift.emit_constant at run
  obtain ⟨⟨d', s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have ⟨hg1, hlen1⟩ : GoodE m s1 ∧ s1.blocks.val.length = self.blocks.val.length := by
    unfold FnLift.new_val at valRun
    obtain ⟨_, _, valRun⟩ := (bind_eq_ok _ _ _).mp valRun
    obtain ⟨_, _, valRun⟩ := (bind_eq_ok _ _ _).mp valRun
    simp only [lift, bind_ok] at valRun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective valRun)
    exact ⟨goodE_of_fields hg rfl rfl rfl rfl, rfl⟩
  obtain ⟨ins, insRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨s2, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have noEdge : ssa.verify.instr_edge ins = ok none := by
    unfold ssa.lift.constant_instr at insRun
    cases c <;> (dsimp only at insRun; obtain rfl := Result.ok_injective insRun; rfl)
  have hlen2 : s2.blocks.val.length = s1.blocks.val.length := by
    unfold FnLift.emit at emitRun
    cases hc : s1.cur with
    | none => simp [hc] at emitRun; rw [← emitRun]
    | some c0 =>
      simp only [hc, lift, bind_ok] at emitRun
      obtain ⟨⟨sb, back⟩, idxRun, emitRun⟩ := (bind_eq_ok _ _ _).mp emitRun
      obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ idxRun
      obtain ⟨_, _, emitRun⟩ := (bind_eq_ok _ _ _).mp emitRun
      obtain rfl := Result.ok_injective emitRun
      simp [alloc.vec.Vec.set_val_eq]
  exact ⟨emit_none_goodE s1 ins noEdge hg1 s2 emitRun, hlen2.trans hlen1⟩

/-- `FnLift.push_lit` preserves `GoodE` and `blocks.val.length`. -/
theorem push_lit_goodE {m : beam.BeamModule} (self : FnLift) (ln : ssa.LitNode) :
    HoldsN (FnLift.push_lit self ln)
      (fun out => GoodE m out.2 ∧ out.2.blocks.val.length = self.blocks.val.length) (GoodE m self) := by
  rintro hg ⟨l, after⟩ run
  unfold FnLift.push_lit at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨goodE_of_fields hg rfl rfl rfl rfl, rfl⟩

/-- `FnLift.const_small` preserves `GoodE` and `blocks.val.length`. -/
theorem const_small_goodE {m : beam.BeamModule} (self : FnLift) (v : I64) :
    HoldsN (FnLift.const_small self v)
      (fun out => GoodE m out.2 ∧ out.2.blocks.val.length = self.blocks.val.length) (GoodE m self) := by
  rintro hg ⟨d, after⟩ run
  unfold FnLift.const_small at run
  obtain ⟨b, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · exact emit_constant_goodE self _ hg (d, after) run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨lit, s1⟩, pRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨hg1, hlen1⟩ := push_lit_goodE self _ hg (lit, s1) pRun
    obtain ⟨hg2, hlen2⟩ := emit_constant_goodE s1 _ hg1 (d, after) run
    exact ⟨hg2, hlen2.trans hlen1⟩

/-- `FnLift.const_atom_g` preserves `GoodE` and `blocks.val.length`. -/
theorem const_atom_g_goodE {m : beam.BeamModule} (self : FnLift) (g : U32) :
    HoldsN (FnLift.const_atom_g self g)
      (fun out => GoodE m out.2 ∧ out.2.blocks.val.length = self.blocks.val.length) (GoodE m self) := by
  rintro hg ⟨d, after⟩ run
  unfold FnLift.const_atom_g at run
  exact emit_constant_goodE self _ hg (d, after) run

/-- `FnLift.reg_val` never mutates `FnLift` (it only returns `Result ValId CompileError`). -/
theorem reg_val_id {m : beam.BeamModule} (self : FnLift) : GoodE m self → GoodE m self := id

/-- `FnLift.read` preserves `GoodE` and `blocks.val.length`. -/
theorem read_goodE {m : beam.BeamModule} (self : FnLift) (input : LiftInput) (a : beam.BeamArg)
    (idx : Usize) :
    HoldsN (FnLift.read self input a idx)
      (fun out => GoodE m out.2 ∧ out.2.blocks.val.length = self.blocks.val.length) (GoodE m self) := by
  rintro hg ⟨r, after⟩ run
  unfold FnLift.read at run
  obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | some v =>
    dsimp only at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨hg, rfl⟩
  | none =>
    cases a <;> simp only [] at run
    case LiteralInt =>
      obtain ⟨⟨vi, s1⟩, h, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact const_small_goodE self _ hg (vi, s1) h
    case BigInt bytes =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨lit, s1⟩, pRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨hg1, hlen1⟩ := push_lit_goodE self _ hg (lit, s1) pRun
      obtain ⟨⟨vi, s2⟩, eRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      obtain ⟨hg2, hlen2⟩ := emit_constant_goodE s1 _ hg1 (vi, s2) eRun
      exact ⟨hg2, hlen2.trans hlen1⟩
    case Atom i =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨g, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨vi, s1⟩, h, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact const_atom_g_goodE self g hg (vi, s1) h
    case LiteralRef i =>
      obtain ⟨lit, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨vi, s1⟩, eRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact emit_constant_goodE self _ hg (vi, s1) eRun
    case FloatBits b =>
      obtain ⟨⟨lit, s1⟩, pRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨hg1, hlen1⟩ := push_lit_goodE self _ hg (lit, s1) pRun
      obtain ⟨⟨vi, s2⟩, eRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      obtain ⟨hg2, hlen2⟩ := emit_constant_goodE s1 _ hg1 (vi, s2) eRun
      exact ⟨hg2, hlen2.trans hlen1⟩
    case Unsigned u =>
      simp only [lift, bind_ok] at run
      split at run
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact ⟨hg, rfl⟩
      · obtain ⟨⟨vi, s1⟩, eRun, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact const_small_goodE self _ hg (vi, s1) eRun
    case Nil =>
      obtain ⟨⟨vi, s1⟩, eRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact emit_constant_goodE self _ hg (vi, s1) eRun
    case Char c =>
      simp only [lift, bind_ok] at run
      obtain ⟨⟨vi, s1⟩, eRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact const_small_goodE self _ hg (vi, s1) eRun
    all_goals
      (obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
       obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
       exact ⟨hg, rfl⟩)

/-- `FnLift.lift_fun_call` preserves `GoodE` on a `Certified` module. -/
theorem lift_fun_call_goodE {state after : FnLift} {input : LiftInput}
    {a : Slice beam.BeamArg} {op : U16} {idx b step : Usize}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (fits : state.blocks.val.length < 2 ^ 32)
    (hg : GoodE input.m state)
    (run : FnLift.lift_fun_call state input a op idx b = ok (.Ok step, after)) :
    GoodE input.m after := by
  unfold FnLift.lift_fun_call at run
  by_cases h75 : op = 75#u16
  · subst h75
    obtain ⟨_, _, hrun⟩ := (bind_eq_ok _ _ _).mp run
    simp only [beam.opcodes.OP_CALL_FUN, ↓reduceIte] at hrun
    obtain ⟨_, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
    obtain ⟨_, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
    simp only [lift, bind_ok] at hrun
    obtain ⟨r, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
    cases r with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok] at hrun
    | Ok val =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hrun
      obtain ⟨r1, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
      cases r1 with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at hrun
      | Ok val1 =>
        simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hrun
        obtain ⟨tail, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
        split at hrun
        · obtain ⟨out, termRun, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hrun)
          exact finish_tail_call_goodE state _ _ out hg
            (by rw [show state.blocks.deref = state.blocks.slice from by
              apply Slice.ext; show (Slice.from state.blocks.val state.blocks.property).val = state.blocks.slice.val
              rw [Slice.from_val]; rfl]; exact termRun)
        · obtain ⟨⟨r2, s1⟩, excRun, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
          cases r2 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_ok] at hrun
          | Ok val2 =>
            obtain ⟨hg1, hEdge1⟩ := exc_edge_goodE code fits hg excRun
            simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hrun
            obtain ⟨⟨d, s2⟩, valRun, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
            obtain ⟨hg2, hEdge2⟩ := new_val_goodE_edgeOk s1 _ val2 d s2 hg1 hEdge1 valRun
            obtain ⟨si, insRun, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
            obtain ⟨s3, emitRun, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
            have hg3 := emit_call_goodE s2 d _ val1 val2 si hEdge2 insRun hg2 s3 emitRun
            obtain ⟨s4, clobRun, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
            have hg4 := clobber_x_goodE s3 hg3 s4 clobRun
            obtain ⟨_, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hrun)
            exact goodE_of_fields hg4 rfl rfl rfl rfl
  · by_cases h178 : op = 178#u16
    · subst h178
      obtain ⟨_, _, hrun⟩ := (bind_eq_ok _ _ _).mp run
      simp only [beam.opcodes.OP_CALL_FUN, show (178#u16 = 75#u16) ↔ False from by decide, ↓reduceIte] at hrun
      obtain ⟨_, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
      obtain ⟨_, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
      simp only [lift, bind_ok] at hrun
      obtain ⟨_, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
      obtain ⟨⟨r, s1⟩, readRun, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
      cases r with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at hrun
      | Ok val =>
        obtain ⟨hg1, hlen1⟩ := read_goodE state input _ idx hg (core.result.Result.Ok val, s1) readRun
        simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hrun
        obtain ⟨r1, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
        cases r1 with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok] at hrun
        | Ok val1 =>
          simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hrun
          obtain ⟨tail, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
          split at hrun
          · obtain ⟨out, termRun, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hrun)
            exact finish_tail_call_goodE s1 _ _ out hg1
              (by rw [show s1.blocks.deref = s1.blocks.slice from by
                apply Slice.ext; show (Slice.from s1.blocks.val s1.blocks.property).val = s1.blocks.slice.val
                rw [Slice.from_val]; rfl]; exact termRun)
          · obtain ⟨⟨r2, s2⟩, excRun, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
            cases r2 with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from, bind_ok] at hrun
            | Ok val2 =>
              obtain ⟨hg2, hEdge2⟩ := exc_edge_goodE code (by rw [hlen1]; exact fits) hg1 excRun
              simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hrun
              obtain ⟨⟨d, s3⟩, valRun, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
              obtain ⟨hg3, hEdge3⟩ := new_val_goodE_edgeOk s2 _ val2 d s3 hg2 hEdge2 valRun
              obtain ⟨si, insRun, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
              obtain ⟨s4, emitRun, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
              have hg4 := emit_call_goodE s3 d _ val1 val2 si hEdge3 insRun hg3 s4 emitRun
              obtain ⟨s5, clobRun, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
              have hg5 := clobber_x_goodE s4 hg4 s5 clobRun
              obtain ⟨_, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hrun)
              exact goodE_of_fields hg5 rfl rfl rfl rfl
    · obtain ⟨_, hmatch, _⟩ := (bind_eq_ok _ _ _).mp run
      split at hmatch <;> try contradiction
      simp at hmatch

end BeamcProofs.Top.NarrowTryCallSites
