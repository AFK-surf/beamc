import BeamcProofs.Top.NarrowTryBsMatch

/-!
# Goal-directed `HoldsOk` and `FnLift.lift_bs_match_command` (`NarrowTryBsMatchCmd`)

Proves `GoodE` preservation across `FnLift.lift_bs_match_command` top-down (O(N), seconds to
compile). `HoldsOk` only obligates `.Ok` outcomes, so every `.Err` / `from_residual` branch
closes in one step.
-/

namespace BeamcProofs.Top.NarrowTryBsMatchCmd

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.NarrowRawTryEdges (GoodE)
open BeamcProofs.Top.NarrowTryEdgesWalk (prim0_goodE)
open BeamcProofs.Top.NarrowTryCallSites (prim1_goodE read_goodE const_small_goodE)
open BeamcProofs.Top.NarrowTryRuntimeSites (write_goodE)
open BeamcProofs.Top.NarrowTryOtherSites (emit_blocks_len)
open BeamcProofs.Top.NarrowTryBsMatch (test_goodE prim0_blocks_len prim1_blocks_len
  write_blocks_len exc_edge_goodE_len)

/-- `HoldsOk m s action`: whenever `action` returns `(.Ok val, after)`, `blocks.val.length`
never shrinks and `GoodE m` is preserved provided `after.blocks` fits in `U32`. -/
def HoldsOk {α : Type} (m : beam.BeamModule) (s : FnLift)
    (action : Result (core.result.Result α beamc_core.CompileError × FnLift)) : Prop :=
  ∀ val after, action = ok (.Ok val, after) →
    s.blocks.val.length ≤ after.blocks.val.length ∧
    (after.blocks.val.length < 2 ^ 32 → GoodE m s → GoodE m after)

private theorem new_val_blocks (self after : FnLift) {t : ssa.ValType} {d : ssa.ValId}
    (run : FnLift.new_val self t = ok (d, after)) : after.blocks = self.blocks := by
  unfold FnLift.new_val at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  rfl

private theorem emit_constant_blocks_len (self after : FnLift) (c : ssa.lift.TermConstant)
    {d : ssa.ValId} (run : FnLift.emit_constant self c = ok (d, after)) :
    after.blocks.val.length = self.blocks.val.length := by
  unfold FnLift.emit_constant at run
  obtain ⟨⟨_, s1⟩, nv, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨s2, em, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  rw [emit_blocks_len s1 s2 _ em, new_val_blocks self s1 nv]

private theorem push_lit_blocks (self after : FnLift) (ln : ssa.LitNode) {l : U32}
    (run : FnLift.push_lit self ln = ok (l, after)) : after.blocks = self.blocks := by
  unfold FnLift.push_lit at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  rfl

private theorem const_small_blocks_len (self after : FnLift) (v : I64) {d : ssa.ValId}
    (run : FnLift.const_small self v = ok (d, after)) :
    after.blocks.val.length = self.blocks.val.length := by
  unfold FnLift.const_small at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · exact emit_constant_blocks_len self after _ run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, s1⟩, pl, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [emit_constant_blocks_len s1 after _ run, push_lit_blocks self s1 _ pl]

private theorem read_blocks_len (self after : FnLift) (input : LiftInput) (a : beam.BeamArg)
    (idx : Usize) {r : core.result.Result ssa.ValId beamc_core.CompileError}
    (run : FnLift.read self input a idx = ok (r, after)) :
    after.blocks.val.length = self.blocks.val.length := by
  unfold FnLift.read at run
  obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | some _ =>
    dsimp only at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); rfl
  | none =>
    cases a <;> simp only [] at run
    case LiteralInt =>
      obtain ⟨⟨_, s1⟩, h, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact const_small_blocks_len self s1 _ h
    case BigInt =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s1⟩, pRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s2⟩, eRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      rw [emit_constant_blocks_len s1 s2 _ eRun, push_lit_blocks self s1 _ pRun]
    case Atom =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s1⟩, h, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact emit_constant_blocks_len self s1 _ h
    case LiteralRef =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s1⟩, eRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact emit_constant_blocks_len self s1 _ eRun
    case FloatBits =>
      obtain ⟨⟨_, s1⟩, pRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s2⟩, eRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      rw [emit_constant_blocks_len s1 s2 _ eRun, push_lit_blocks self s1 _ pRun]
    case Unsigned =>
      simp only [lift, bind_ok] at run
      split at run
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); rfl
      · obtain ⟨⟨_, s1⟩, h, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact const_small_blocks_len self s1 _ h
    case Nil =>
      obtain ⟨⟨_, s1⟩, eRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact emit_constant_blocks_len self s1 _ eRun
    case Char =>
      simp only [lift, bind_ok] at run
      obtain ⟨⟨_, s1⟩, h, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact const_small_blocks_len self s1 _ h
    all_goals
      (obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
       obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); rfl)

private theorem holdsOk_ok {α : Type} {m : beam.BeamModule} {s : FnLift} (v : α) :
    HoldsOk m s (ok (.Ok v, s)) := by
  intro _ _ h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨Nat.le_refl _, fun _ hg => hg⟩

private theorem holdsOk_err {α : Type} {m : beam.BeamModule} {s : FnLift}
    (e : beamc_core.CompileError) :
    HoldsOk m s (ok ((core.result.Result.Err e : core.result.Result α beamc_core.CompileError), s)) := by
  intro _ _ h
  obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective h)
  cases heq

private theorem holdsOk_fail {α : Type} {m : beam.BeamModule} {s : FnLift} {e : Error} :
    HoldsOk m s (fail e : Result (core.result.Result α beamc_core.CompileError × FnLift)) := by
  intro _ _ h; simp at h

private theorem holdsOk_pure {α β : Type} {m : beam.BeamModule} {s : FnLift}
    {first : Result α} {next : α → Result (core.result.Result β beamc_core.CompileError × FnLift)}
    (hnext : ∀ x, HoldsOk m s (next x)) :
    HoldsOk m s (first >>= next) := by
  intro v after h
  obtain ⟨x, _, h⟩ := (bind_eq_ok _ _ _).mp h
  exact hnext x v after h

private theorem holdsOk_branch_ok {α β : Type} {m : beam.BeamModule} {s : FnLift} (v : α)
    {next : core.ops.control_flow.ControlFlow (core.result.Result Never beamc_core.CompileError) α →
      Result (core.result.Result β beamc_core.CompileError × FnLift)}
    (hnext : HoldsOk m s (next (.Continue v))) :
    HoldsOk m s (core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok v : core.result.Result α beamc_core.CompileError) >>= next) := by
  intro val after h
  obtain ⟨cf, cfR, h⟩ := (bind_eq_ok _ _ _).mp h
  change ok (core.ops.control_flow.ControlFlow.Continue v) = ok cf at cfR
  obtain rfl := Result.ok_injective cfR
  exact hnext val after h

private theorem holdsOk_from_residual {α : Type} {m : beam.BeamModule} {s : FnLift}
    (residual : core.result.Result Never beamc_core.CompileError) :
    HoldsOk m s (do
      let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        α (core.convert.FromSame beamc_core.CompileError) residual
      ok (r1, s)) := by
  cases residual with
  | Ok n => exact nomatch n
  | Err e =>
    intro _ _ h
    obtain ⟨r1, h1, h2⟩ := (bind_eq_ok _ _ _).mp h
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h1
    simp only [core.convert.FromSame.from, Bind.bind, bind_ok] at h1
    obtain rfl := Result.ok_injective h1
    obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective h2)
    cases heq

private theorem holdsOk_ite {α : Type} {m : beam.BeamModule} {s : FnLift}
    {c : Prop} [Decidable c]
    {t e : Result (core.result.Result α beamc_core.CompileError × FnLift)}
    (ht : c → HoldsOk m s t) (he : ¬ c → HoldsOk m s e) :
    HoldsOk m s (if c then t else e) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ht h
  · simp only [h, ↓reduceIte]; exact he h

private theorem holdsOk_const_small_bind {m : beam.BeamModule} {s : FnLift} (v : I64)
    {next : ssa.ValId × FnLift → Result (core.result.Result Usize beamc_core.CompileError × FnLift)}
    (hnext : ∀ d s1, HoldsOk m s1 (next (d, s1))) :
    HoldsOk m s (FnLift.const_small s v >>= next) := by
  intro out after h
  obtain ⟨⟨d, s1⟩, csR, h2⟩ := (bind_eq_ok _ _ _).mp h
  have hlen1 := const_small_blocks_len s s1 v csR
  obtain ⟨hle2, hg2⟩ := hnext d s1 out after h2
  exact ⟨by omega, fun hfits hg => hg2 hfits (const_small_goodE s v hg (d, s1) csR).1⟩

/-- `NeverOk act`: `act` never returns `.Ok`. -/
private def NeverOk {α : Type}
    (act : Result (core.result.Result α beamc_core.CompileError × FnLift)) : Prop :=
  ∀ val after, act ≠ ok (.Ok val, after)

private theorem neverOk_from_residual {α : Type} {s : FnLift}
    (residual : core.result.Result Never beamc_core.CompileError) :
    NeverOk (do
      let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        α (core.convert.FromSame beamc_core.CompileError) residual
      ok (r1, s)) := by
  intro _ _ h
  exact absurd h (by
    cases residual with
    | Ok n => exact nomatch n
    | Err e =>
      intro h'
      obtain ⟨r1, h1, h2⟩ := (bind_eq_ok _ _ _).mp h'
      rw [show core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            α (core.convert.FromSame beamc_core.CompileError) (core.result.Result.Err e) =
            ok (core.result.Result.Err e) by
          unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          simp [core.convert.FromSame.from, Bind.bind]] at h1
      obtain rfl := Result.ok_injective h1
      obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective h2)
      cases heq)

private theorem neverOk_branch_err {α β : Type} (e : beamc_core.CompileError)
    {next : core.ops.control_flow.ControlFlow (core.result.Result Never beamc_core.CompileError) α →
      Result (core.result.Result β beamc_core.CompileError × FnLift)}
    (hnext : NeverOk (next (.Break (.Err e)))) :
    NeverOk (core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Err e : core.result.Result α beamc_core.CompileError) >>= next) := by
  intro val after h
  obtain ⟨cf, cfR, h⟩ := (bind_eq_ok _ _ _).mp h
  change ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e)) = ok cf at cfR
  obtain rfl := Result.ok_injective cfR
  exact hnext val after h

private theorem holdsOk_seq_res {α β : Type} {m : beam.BeamModule} {s : FnLift}
    {first : Result (core.result.Result α beamc_core.CompileError × FnLift)}
    {next : core.result.Result α beamc_core.CompileError × FnLift →
      Result (core.result.Result β beamc_core.CompileError × FnLift)}
    (hfirst : ∀ v s1, first = ok (.Ok v, s1) →
      s.blocks.val.length ≤ s1.blocks.val.length ∧
      (s1.blocks.val.length < 2 ^ 32 → GoodE m s → GoodE m s1))
    (hnext_err : ∀ e s1, NeverOk (next (.Err e, s1)))
    (hnext_ok : ∀ v s1, HoldsOk m s1 (next (.Ok v, s1))) :
    HoldsOk m s (first >>= next) := by
  intro val after h
  obtain ⟨⟨r, s1⟩, h1, h2⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e => exact absurd h2 (hnext_err e s1 val after)
  | Ok v =>
    obtain ⟨hle1, hg1⟩ := hfirst v s1 h1
    obtain ⟨hle2, hg2⟩ := hnext_ok v s1 val after h2
    exact ⟨by omega, fun hfits hg => hg2 hfits (hg1 (by omega) hg)⟩

private theorem holdsOk_read_bind {s : FnLift} {input : LiftInput} (a : beam.BeamArg) (idx : Usize)
    {next : core.result.Result ssa.ValId beamc_core.CompileError × FnLift →
      Result (core.result.Result Usize beamc_core.CompileError × FnLift)}
    (hnext_err : ∀ e s1, NeverOk (next (.Err e, s1)))
    (hnext_ok : ∀ v s1, HoldsOk input.m s1 (next (.Ok v, s1))) :
    HoldsOk input.m s (FnLift.read s input a idx >>= next) :=
  holdsOk_seq_res
    (fun v s1 r => ⟨by rw [read_blocks_len s s1 input a idx r],
      fun _ hg => (read_goodE s input a idx hg (.Ok v, s1) r).1⟩)
    hnext_err hnext_ok

private theorem holdsOk_test_bind {m : beam.BeamModule} {s : FnLift} {input : LiftInput}
    (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId) (fail_lab : U32) (idx : Usize)
    {next : core.result.Result Unit beamc_core.CompileError × FnLift →
      Result (core.result.Result Usize beamc_core.CompileError × FnLift)}
    (hnext_err : ∀ e s1, NeverOk (next (.Err e, s1)))
    (hnext_ok : ∀ v s1, HoldsOk m s1 (next (.Ok v, s1))) :
    HoldsOk m s (FnLift.test s input op args fail_lab idx >>= next) :=
  holdsOk_seq_res (fun _ _ r => test_goodE s input op args fail_lab idx r) hnext_err hnext_ok

private theorem holdsOk_write_bind {m : beam.BeamModule} {s : FnLift} {input : LiftInput}
    (dst : beam.BeamArg) (val : ssa.ValId) (idx : Usize)
    {next : core.result.Result Unit beamc_core.CompileError × FnLift →
      Result (core.result.Result Usize beamc_core.CompileError × FnLift)}
    (hnext_err : ∀ e s1, NeverOk (next (.Err e, s1)))
    (hnext_ok : ∀ v s1, HoldsOk m s1 (next (.Ok v, s1))) :
    HoldsOk m s (FnLift.write s input dst val idx >>= next) :=
  holdsOk_seq_res
    (fun v s1 r => ⟨by rw [write_blocks_len s s1 input dst val idx r],
      fun _ hg => write_goodE s input dst val idx hg (.Ok v, s1) r⟩)
    hnext_err hnext_ok

/-- `HoldsOk` carrying `EdgeOk m s e` after `exc_edge`. -/
private def HoldsOkE (m : beam.BeamModule) (s : FnLift) (e : Option ssa.BlockId)
    (act : Result (core.result.Result Usize beamc_core.CompileError × FnLift)) : Prop :=
  ∀ val after, act = ok (.Ok val, after) →
    s.blocks.val.length ≤ after.blocks.val.length ∧
    (after.blocks.val.length < 2 ^ 32 → GoodE m s →
      BeamcProofs.Top.NarrowTryEdgesWalk.EdgeOk m s e → GoodE m after)

private theorem holdsOkE_of_holdsOk {m : beam.BeamModule} {s : FnLift} {e : Option ssa.BlockId}
    {act : Result (core.result.Result Usize beamc_core.CompileError × FnLift)}
    (h : HoldsOk m s act) : HoldsOkE m s e act :=
  fun val after r => ⟨(h val after r).1, fun hfits hg _ => (h val after r).2 hfits hg⟩

private theorem holdsOkE_branch_ok {α : Type} {m : beam.BeamModule} {s : FnLift}
    {e : Option ssa.BlockId} (v : α)
    {next : core.ops.control_flow.ControlFlow (core.result.Result Never beamc_core.CompileError) α →
      Result (core.result.Result Usize beamc_core.CompileError × FnLift)}
    (hnext : HoldsOkE m s e (next (.Continue v))) :
    HoldsOkE m s e (core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok v : core.result.Result α beamc_core.CompileError) >>= next) := by
  intro val after h
  obtain ⟨cf, cfR, h⟩ := (bind_eq_ok _ _ _).mp h
  change ok (core.ops.control_flow.ControlFlow.Continue v) = ok cf at cfR
  obtain rfl := Result.ok_injective cfR
  exact hnext val after h

private theorem holdsOk_exc_bind {s : FnLift} {input : LiftInput} {idx : Usize}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    {next : core.result.Result (Option ssa.BlockId) beamc_core.CompileError × FnLift →
      Result (core.result.Result Usize beamc_core.CompileError × FnLift)}
    (hnext_err : ∀ e s1, NeverOk (next (.Err e, s1)))
    (hnext_ok : ∀ e s1, HoldsOkE input.m s1 e (next (.Ok e, s1))) :
    HoldsOk input.m s (FnLift.exc_edge s input idx >>= next) := by
  intro val after h
  obtain ⟨⟨r, s1⟩, excR, h2⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e => exact absurd h2 (hnext_err e s1 val after)
  | Ok e =>
    obtain ⟨hle1, hge1⟩ := exc_edge_goodE_len code excR
    obtain ⟨hle2, hg2⟩ := hnext_ok e s1 val after h2
    exact ⟨by omega, fun hfits hg =>
      let ⟨hg1, hE1⟩ := hge1 (by omega) hg
      hg2 hfits hg1 hE1⟩

private theorem holdsOkE_prim0_bind {m : beam.BeamModule} {s : FnLift}
    (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId) (e : Option ssa.BlockId)
    {next : FnLift → Result (core.result.Result Usize beamc_core.CompileError × FnLift)}
    (hnext : ∀ s1, HoldsOk m s1 (next s1)) :
    HoldsOkE m s e (FnLift.prim0 s op args e >>= next) := by
  intro val after h
  obtain ⟨s1, p0R, h2⟩ := (bind_eq_ok _ _ _).mp h
  have hlen1 := prim0_blocks_len s s1 op args e p0R
  obtain ⟨hle2, hg2⟩ := hnext s1 val after h2
  exact ⟨by omega, fun hfits hg hE => hg2 hfits (prim0_goodE s op args e hE hg s1 p0R)⟩

private theorem holdsOkE_prim1_bind {m : beam.BeamModule} {s : FnLift}
    (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId) (t : ssa.ValType) (e : Option ssa.BlockId)
    {next : ssa.ValId × FnLift → Result (core.result.Result Usize beamc_core.CompileError × FnLift)}
    (hnext : ∀ d s1, HoldsOk m s1 (next (d, s1))) :
    HoldsOkE m s e (FnLift.prim1 s op args t e >>= next) := by
  intro val after h
  obtain ⟨⟨d, s1⟩, p1R, h2⟩ := (bind_eq_ok _ _ _).mp h
  have hlen1 := prim1_blocks_len s s1 op args t e p1R
  obtain ⟨hle2, hg2⟩ := hnext d s1 val after h2
  exact ⟨by omega, fun hfits hg hE => hg2 hfits (prim1_goodE s op args t e hE hg (d, s1) p1R)⟩

private theorem holdsOkE_pure {α : Type} {m : beam.BeamModule} {s : FnLift} {e : Option ssa.BlockId}
    {first : Result α} {next : α → Result (core.result.Result Usize beamc_core.CompileError × FnLift)}
    (hnext : ∀ x, HoldsOkE m s e (next x)) :
    HoldsOkE m s e (first >>= next) := by
  intro v after h
  obtain ⟨x, _, h⟩ := (bind_eq_ok _ _ _).mp h
  exact hnext x v after h

local macro "peel_try" : tactic =>
  `(tactic| (
    apply holdsOk_pure; intro _
    split
    swap
    exact holdsOk_from_residual _))

local macro "close_never" : tactic =>
  `(tactic| (
    intro _ _
    try dsimp only
    apply neverOk_branch_err
    try dsimp only
    exact neverOk_from_residual _))

local macro "close_test_ret" : tactic =>
  `(tactic| (
    apply holdsOk_test_bind
    · close_never
    · intro _ _
      try dsimp only
      apply holdsOk_branch_ok
      try dsimp only
      apply holdsOk_pure; intro _
      apply holdsOk_pure; intro _
      exact holdsOk_ok _))

local macro "close_ensure_inner" : tactic =>
  `(tactic| (
    apply holdsOk_pure; intro _
    apply holdsOk_ite <;> intro _
    · apply holdsOk_const_small_bind; intro _ _
      try dsimp only
      apply holdsOk_pure; intro _
      close_test_ret
    · apply holdsOk_pure; intro _
      peel_try
      apply holdsOk_pure; intro _
      close_test_ret))

local macro "close_bs_get" code:ident : tactic =>
  `(tactic| (
    apply holdsOk_pure; intro _
    apply holdsOk_pure; intro _
    apply holdsOk_pure; intro _
    peel_try
    apply holdsOk_pure; intro _
    apply holdsOk_pure; intro _
    apply holdsOk_pure; intro _
    peel_try
    apply holdsOk_pure; intro _
    apply holdsOk_pure; intro _
    apply holdsOk_read_bind
    · close_never
    · intro _ _
      try dsimp only
      apply holdsOk_branch_ok
      try dsimp only
      apply holdsOk_pure; intro _
      apply holdsOk_pure; intro _
      apply holdsOk_pure; intro _
      peel_try
      apply holdsOk_exc_bind $code
      · close_never
      · intro _ _
        try dsimp only
        apply holdsOkE_branch_ok
        try dsimp only
        apply holdsOkE_pure; intro _
        apply holdsOkE_prim1_bind
        · intro _ _
          try dsimp only
          apply holdsOk_pure; intro _
          apply holdsOk_pure; intro _
          apply holdsOk_write_bind
          · close_never
          · intro _ _
            try dsimp only
            apply holdsOk_branch_ok
            try dsimp only
            apply holdsOk_pure; intro _
            apply holdsOk_pure; intro _
            exact holdsOk_ok _))

/-- `FnLift.lift_bs_match_command` satisfies `HoldsOk` on a `Certified` module. -/
theorem lift_bs_match_command_holdsOk (state : FnLift) (input : LiftInput)
    (l : Slice beam.BeamArg) (k : Usize) (ctx_v : ssa.ValId) (fail_lab : U32) (idx : Usize)
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins) :
    HoldsOk input.m state (FnLift.lift_bs_match_command state input l k ctx_v fail_lab idx) := by
  unfold FnLift.lift_bs_match_command
  apply holdsOk_pure; intro _
  apply holdsOk_pure; intro _
  peel_try
  apply holdsOk_pure; intro _
  apply holdsOk_ite <;> intro _
  · apply holdsOk_pure; intro _; exact holdsOk_err _
  · apply holdsOk_pure; intro _
    apply holdsOk_pure; intro _
    apply holdsOk_ite <;> intro _
    · -- ensure_at_least
      apply holdsOk_pure; intro _
      apply holdsOk_pure; intro _
      apply holdsOk_ite <;> intro _
      · apply holdsOk_pure; intro _
        apply holdsOk_pure; intro _
        apply holdsOk_pure; intro _
        peel_try
        close_ensure_inner
      · close_ensure_inner
    · apply holdsOk_pure; intro _
      apply holdsOk_ite <;> intro _
      · -- ensure_exactly
        apply holdsOk_pure; intro _
        apply holdsOk_pure; intro _
        apply holdsOk_ite <;> intro _
        · apply holdsOk_pure; intro _
          apply holdsOk_pure; intro _
          apply holdsOk_pure; intro _
          peel_try
          close_ensure_inner
        · close_ensure_inner
      · apply holdsOk_pure; intro _
        apply holdsOk_ite <;> intro _
        · -- integer
          apply holdsOk_ite <;> intro _ <;> close_bs_get code
        · apply holdsOk_pure; intro _
          apply holdsOk_ite <;> intro _
          · -- binary
            apply holdsOk_ite <;> intro _ <;> close_bs_get code
          · apply holdsOk_pure; intro _
            apply holdsOk_ite <;> intro _
            · -- skip
              apply holdsOk_pure; intro _
              apply holdsOk_pure; intro _
              apply holdsOk_pure; intro _
              peel_try
              apply holdsOk_pure; intro _
              apply holdsOk_read_bind
              · close_never
              · intro _ _
                try dsimp only
                apply holdsOk_branch_ok
                try dsimp only
                apply holdsOk_exc_bind code
                · close_never
                · intro _ _
                  try dsimp only
                  apply holdsOkE_branch_ok
                  try dsimp only
                  apply holdsOkE_pure; intro _
                  apply holdsOkE_prim0_bind
                  · intro _
                    try dsimp only
                    apply holdsOk_pure; intro _
                    apply holdsOk_pure; intro _
                    exact holdsOk_ok _
            · apply holdsOk_pure; intro _
              apply holdsOk_ite <;> intro _
              · -- get_tail
                apply holdsOk_exc_bind code
                · close_never
                · intro _ _
                  try dsimp only
                  apply holdsOkE_branch_ok
                  try dsimp only
                  apply holdsOkE_pure; intro _
                  apply holdsOkE_prim1_bind
                  · intro _ _
                    try dsimp only
                    apply holdsOk_pure; intro _
                    apply holdsOk_pure; intro _
                    apply holdsOk_write_bind
                    · close_never
                    · intro _ _
                      try dsimp only
                      apply holdsOk_branch_ok
                      try dsimp only
                      apply holdsOk_pure; intro _
                      apply holdsOk_pure; intro _
                      exact holdsOk_ok _
              · -- =:=
                apply holdsOk_pure; intro _
                apply holdsOk_pure; intro _
                apply holdsOk_pure; intro _
                peel_try
                apply holdsOk_ite <;> intro _
                · apply holdsOk_pure; intro _; exact holdsOk_err _
                · apply holdsOk_pure; intro _
                  apply holdsOk_pure; intro _
                  apply holdsOk_pure; intro _
                  peel_try
                  apply holdsOk_pure; intro _
                  apply holdsOk_pure; intro _
                  close_test_ret

/-- Corollary in the exact shape used by `lift_bs_match` / `lift_instr`. -/
theorem lift_bs_match_command_goodE {state after : FnLift} {input : LiftInput}
    {l : Slice beam.BeamArg} {k : Usize} {ctx_v : ssa.ValId} {fail_lab : U32} {idx : Usize}
    {step : Usize}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (fits : after.blocks.val.length < 2 ^ 32)
    (hg : GoodE input.m state)
    (run : FnLift.lift_bs_match_command state input l k ctx_v fail_lab idx = ok (.Ok step, after)) :
    GoodE input.m after :=
  (lift_bs_match_command_holdsOk state input l k ctx_v fail_lab idx code step after run).2 fits hg

end BeamcProofs.Top.NarrowTryBsMatchCmd
