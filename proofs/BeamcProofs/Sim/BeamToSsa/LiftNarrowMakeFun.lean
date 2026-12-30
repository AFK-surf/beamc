import BeamcProofs.Sim.BeamToSsa.LiftNarrowEmit

/-!
# Handler-tolerant `make_fun3` and operand helpers

Extends `LiftNarrowEmit` with `DGood` preservation for `push_lit`, `read`, `read_list`, `write`,
and `make_fun3` (171) — zero `hstack = []` or `admitted_not_push` / `admitted_not_handler` premise.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftNarrowCall

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok deref_val push_ok vidx_ok)
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post)
open BeamcProofs.Sim.BeamToSsa.LiftF0Rows (Frame read_list_length)

variable {direct made : ssa.FuncId → Nat → Prop}

theorem push_lit_direct (s : FnLift) (n : ssa.LitNode) (good : DGood direct made s) :
    Post (FnLift.push_lit s n) (fun out => DGood direct made out.2) := by
  rintro ⟨id, after⟩ run
  unfold FnLift.push_lit at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact good

theorem const_small_direct (s : FnLift) (v : I64) (good : DGood direct made s) :
    Post (FnLift.const_small s v) (fun out => DGood direct made out.2) := by
  rintro ⟨d, after⟩ run
  unfold FnLift.const_small at run
  obtain ⟨b, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, s1⟩, litRun, run⟩ := (bind_eq_ok _ _ _).mp run
    exact (emit_constant_direct s1 _ (push_lit_direct s _ good _ litRun) _ run).1
  · simp only [↓reduceIte] at run
    exact (emit_constant_direct s _ good _ run).1

theorem read_direct (s : FnLift) (input : LiftInput) (a : beam.BeamArg) (at' : Usize)
    (good : DGood direct made s) :
    Post (FnLift.read s input a at') (fun out => DGood direct made out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.read at run
  obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | some _ =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact good
  | none =>
    cases a
    case LiteralInt _ =>
      obtain ⟨⟨_, s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact const_small_direct s _ good _ valRun
    case Char _ =>
      simp only [lift, bind_ok] at run
      obtain ⟨⟨_, s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact const_small_direct s _ good _ valRun
    case Unsigned _ =>
      simp only [lift, bind_ok] at run
      split at run
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact good
      · obtain ⟨⟨_, s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact const_small_direct s _ good _ valRun
    case Atom _ =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact (const_atom_g_direct s _ good _ valRun).1
    case Nil =>
      obtain ⟨⟨_, s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact (emit_constant_direct s _ good _ valRun).1
    case LiteralRef _ =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact (emit_constant_direct s _ good _ valRun).1
    case BigInt _ =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s1⟩, litRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s2⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact (emit_constant_direct s1 _ (push_lit_direct s _ good _ litRun) _ valRun).1
    case FloatBits _ =>
      obtain ⟨⟨_, s1⟩, litRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s2⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact (emit_constant_direct s1 _ (push_lit_direct s _ good _ litRun) _ valRun).1
    all_goals
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact good

theorem read_list_direct (s : FnLift) (input : LiftInput) (l : Slice beam.BeamArg) (at' : Usize)
    (good : DGood direct made s) :
    Post (FnLift.read_list s input l at') (fun out => DGood direct made out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.read_list FnLift.read_list_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun state : FnLift × alloc.vec.Vec ssa.ValId × Usize => DGood direct made state.1)
    (fun out => DGood direct made out.2) ?_ ?_ _ _ good run
  · rintro ⟨cur, vs, j⟩ next kept step
    simp only [FnLift.read_list_loop.body] at step
    split at step
    · obtain ⟨a, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, s1⟩, readRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have ok1 := read_direct cur input a at' kept _ readRun
      obtain ⟨cf, cfRun, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        exact ok1
    · cases Result.ok_injective step
  · rintro ⟨cur, vs, j⟩ out kept step
    simp only [FnLift.read_list_loop.body] at step
    split at step
    · obtain ⟨a, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, s1⟩, readRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have ok1 := read_direct cur input a at' kept _ readRun
      obtain ⟨cf, cfRun, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective step))
        exact ok1
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective step))
      exact kept

theorem write_direct (s : FnLift) (input : LiftInput) (a : beam.BeamArg) (v : ssa.ValId)
    (at' : Usize) (good : DGood direct made s) :
    Post (FnLift.write s input a v at') (fun out => DGood direct made out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.write at run
  obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | none =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact good
  | some _ =>
    simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact good

/-- `make_fun3` (171) preserves `DGood` with any handler stack. -/
theorem lift_make_fun_direct (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : DGood direct made s)
    (isList : ∀ x, a.val[2]? = some x → ∃ l, x = .List l)
    (mades : ∀ (a0 : beam.BeamArg) (i : U64) (fe : beam.FunEntry) (c : ssa.FuncId) (st : FnLift)
      (l : alloc.vec.Vec beam.BeamArg),
      a.val[0]? = some a0 → ssa.lift.uval a0 = ok i →
      input.m.funs.val[(UScalar.cast .Usize i).val]? = some fe →
      FnLift.local_callee st input fe.label idx = ok (.Ok c) →
      a.val[2]? = some (.List l) → made c l.val.length) :
    Post (FnLift.lift_apply_or_make_fun s input a 171#u16 idx) (fun out => DGood direct made out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_apply_or_make_fun at run
  obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i, iRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i1, i1Run, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨fe, feAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rc, calleeRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases rc with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact good
  | Ok callee =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    obtain ⟨envArg, envAt, run⟩ := (bind_eq_ok _ _ _).mp run
    have envAt' : a.val[2]? = some envArg := by
      obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ envAt; rw [e]; simp
    obtain ⟨l, rfl⟩ := isList envArg envAt'
    obtain ⟨elems, elemsRun, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [ssa.lift.list_of] at elemsRun
    obtain rfl := Result.ok_injective elemsRun
    obtain ⟨⟨rr, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have readLen := read_list_length s input _ idx _ readRun
    have ok1 := read_list_direct s input _ idx good _ readRun
    obtain ⟨cf1, cf1Run, run⟩ := (bind_eq_ok _ _ _).mp run
    cases rr with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
      obtain rfl := Result.ok_injective cf1Run
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ok1
    | Ok vs =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
      obtain rfl := Result.ok_injective cf1Run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      split at run
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact ok1
      · obtain ⟨⟨d, s2⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨ok2, -⟩ := new_val_direct s1 _ ok1 _ valRun
        obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
        simp only [ssa.lift.make_fun_instr] at siRun
        obtain rfl := Result.ok_injective siRun
        obtain ⟨s3, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
        have made' : made callee vs.val.length := by
          rw [readLen vs rfl, deref_val]
          refine mades a0 i fe callee s l ?_ iRun ?_ calleeRun envAt'
          · obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ a0At; rw [e]; simp
          · obtain rfl : UScalar.cast .Usize i = i1 := by
              simp only [lift] at i1Run; exact Result.ok_injective i1Run
            obtain ⟨hi, e⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ feAt
            rw [e]; exact List.getElem?_eq_getElem hi
        obtain ⟨ok3, -⟩ := emit_direct s2 (.MakeFun d callee vs) made' ok2 _ emitRun
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨r2, s4⟩, writeRun, run⟩ := (bind_eq_ok _ _ _).mp run
        have ok4 := write_direct s3 input _ d idx ok3 _ writeRun
        obtain ⟨cf2, cf2Run, run⟩ := (bind_eq_ok _ _ _).mp run
        cases r2 with
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
          obtain rfl := Result.ok_injective cf2Run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact ok4
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
          obtain rfl := Result.ok_injective cf2Run
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok] at run
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact ok4

end BeamcProofs.Sim.BeamToSsa.LiftNarrowCall
