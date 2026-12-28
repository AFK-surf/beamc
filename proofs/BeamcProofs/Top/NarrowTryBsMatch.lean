import BeamcProofs.Top.NarrowTryRecordBifSites
import BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth

/-!
# `GoodEFit` framework, `branch_on`/`test`, and `lift_bs_match_command` (`NarrowTryBsMatch`)

Defines `HoldsE` (growth + `GoodE` preservation whenever the output block vector fits in `U32`),
proves `branch_on`, `test`, and `lift_bs_match_command` (`GoodE` across all 7 bit-syntax commands,
including all 6 `exc_edge` call sites).
-/

namespace BeamcProofs.Top.NarrowTryBsMatch

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok deref_val)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.NarrowRawTryEdges (GoodE exc_edge_goodE emit_goodE)
open BeamcProofs.Top.NarrowTryEdgesOk (emit_none_goodE new_block_goodE terminate_block_goodE)
open BeamcProofs.Top.NarrowTryEdgesWalk (EdgeOk edgeOk_none prim0_goodE)
open BeamcProofs.Top.NarrowTryCallEdges (goodE_of_fields edgeOk_of_fields new_val_goodE_edgeOk)
open BeamcProofs.Top.NarrowTryCallSites (prim1_goodE read_goodE)
open BeamcProofs.Top.NarrowTryRuntimeSites (write_goodE)
open BeamcProofs.Top.NarrowTryOtherSites (emit_blocks_len)

/-- `v.slice` equals `v.deref`. -/
private theorem vec_slice_eq_deref {α : Type} (v : alloc.vec.Vec α) : v.slice = v.deref :=
  Eq.symm (by
    apply Slice.ext
    show (Slice.from v.val v.property).val = v.slice.val
    rw [Slice.from_val]
    rfl)

/-- `FnLift.new_block` always grows `blocks.val.length` by 1. -/
private theorem new_block_blocks_len (self after : FnLift) {t : ssa.BlockId}
    (run : FnLift.new_block self = ok (t, after)) :
    after.blocks.val.length = self.blocks.val.length + 1 := by
  unfold FnLift.new_block at run
  simp only [lift, bind_ok] at run
  obtain ⟨bs, pushR, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  simp [BeamcProofs.Ssa.push_ok _ _ _ pushR]

/-- `FnLift.new_block` preserves `GoodE` and increases `blocks.val.length` by 1. -/
theorem new_block_goodE_len {m : beam.BeamModule} (self : FnLift)
    (fits : self.blocks.val.length < 2 ^ 32) {t : ssa.BlockId} {after : FnLift}
    (run : FnLift.new_block self = ok (t, after)) :
    after.blocks.val.length = self.blocks.val.length + 1 ∧ (GoodE m self → GoodE m after) :=
  ⟨new_block_blocks_len self after run, fun hg => new_block_goodE self fits hg (t, after) run⟩

/-- `ssa.lift.terminate_block` preserves `blocks.val.length` and every block other than `cur`. -/
private theorem terminate_block_len_keep (blocks : Slice ssa.SsaBlock) (cur : Option U32)
    (term : ssa.SsaTerm) {out : Slice ssa.SsaBlock × Option U32}
    (run : ssa.lift.terminate_block blocks cur term = ok out) :
    out.1.val.length = blocks.val.length ∧
    ∀ k : Nat, (∀ c, cur = some c → c.val ≠ k) → out.1.val[k]? = blocks.val[k]? := by
  unfold ssa.lift.terminate_block at run
  cases hc : cur with
  | none =>
    simp [hc] at run
    obtain ⟨rfl, _⟩ := run
    exact ⟨rfl, fun _ _ => rfl⟩
  | some c0 =>
    simp only [hc, lift, bind_ok] at run
    obtain ⟨⟨sb, back⟩, idxR, run⟩ := (bind_eq_ok _ _ _).mp run
    unfold Slice.index_mut_usize at idxR
    obtain ⟨_, _, idxR⟩ := (bind_eq_ok _ _ _).mp idxR
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective idxR)
    obtain ⟨⟨sb1, back1⟩, idxR1, run⟩ := (bind_eq_ok _ _ _).mp run
    unfold Slice.index_mut_usize at idxR1
    obtain ⟨_, _, idxR1⟩ := (bind_eq_ok _ _ _).mp idxR1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective idxR1)
    obtain ⟨hEq, _⟩ := Prod.mk.inj (Result.ok_injective run)
    rw [← hEq, Slice.set_val_eq, Slice.set_val_eq]
    refine ⟨by simp, fun k hne => ?_⟩
    have hcv : (UScalar.cast .Usize c0).val = c0.val := by scalar_tac
    simp [hcv, List.getElem?_set_ne (hne c0 rfl)]

/-- `ssa.lift.finish_branch` preserves `GoodE` and `blocks.val.length` when the continuation
block `tb` is already `.Unreachable` and distinct from `self.cur`. -/
theorem finish_branch_goodE {m : beam.BeamModule} (self : FnLift)
    (cond : ssa.ValId) (tb : ssa.BlockId) (fb : ssa.BlockId) (fargs : alloc.vec.Vec ssa.ValId)
    {out : Slice ssa.SsaBlock × Option U32}
    (htbUnreach : ∃ blk, self.blocks.val[tb.val]? = some blk ∧ blk.term = .Unreachable)
    (hneq : ∀ c, self.cur = some c → c.val ≠ tb.val)
    (run : ssa.lift.finish_branch self.blocks.deref self.cur cond tb fb fargs = ok out) :
    out.1.val.length = self.blocks.val.length ∧
    (GoodE m self → GoodE m { self with blocks := { slice := out.1 }, cur := out.2 }) := by
  unfold ssa.lift.finish_branch at run
  obtain ⟨⟨blocks1, o1⟩, tbRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  obtain ⟨hlen, hkeep⟩ := terminate_block_len_keep self.blocks.deref self.cur _ tbRun
  refine ⟨by simpa [deref_val] using hlen, fun hg => ?_⟩
  have hg1 := terminate_block_goodE self _ (blocks1, o1) hg tbRun
  have htbAfter : ∃ blk, blocks1.val[tb.val]? = some blk ∧ blk.term = .Unreachable := by
    rw [hkeep tb.val hneq]
    simpa [deref_val] using htbUnreach
  refine ⟨hg1.1, ?_, hg1.2.2⟩
  intro c hc
  have rflC : c = tb := (Option.some.inj hc).symm
  subst rflC
  exact htbAfter

/-- `FnLift.branch_on` preserves `GoodE` and grows `blocks.val.length` by at most 1. -/
theorem branch_on_goodE {m : beam.BeamModule} (self : FnLift) (input : LiftInput)
    (cond : ssa.ValId) (fail_lab : U32) (idx : Usize)
    {res : core.result.Result Unit beamc_core.CompileError} {after : FnLift}
    (run : FnLift.branch_on self input cond fail_lab idx = ok (res, after)) :
    self.blocks.val.length ≤ after.blocks.val.length ∧
    (after.blocks.val.length < 2 ^ 32 → GoodE m self → GoodE m after) := by
  unfold FnLift.branch_on at run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok] at run
    obtain ⟨_, rfl⟩ := run
    exact ⟨Nat.le_refl _, fun _ hg => hg⟩
  | Ok val =>
    rcases val with ⟨eb, eargs⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨cont1, s1⟩, nbRun, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [lift, bind_ok] at run
    obtain ⟨⟨s2, o⟩, fbRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    have hnb_len : s1.blocks.val.length = self.blocks.val.length + 1 :=
      new_block_blocks_len self s1 nbRun
    rw [vec_slice_eq_deref] at fbRun
    have hlen_fb : s2.val.length = s1.blocks.val.length := by
      unfold ssa.lift.finish_branch at fbRun
      obtain ⟨⟨blocks1, o1⟩, tbRun, fbRun⟩ := (bind_eq_ok _ _ _).mp fbRun
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective fbRun)
      simpa [deref_val] using (terminate_block_len_keep s1.blocks.deref s1.cur _ tbRun).1
    refine ⟨by change self.blocks.val.length ≤ s2.val.length; rw [hlen_fb, hnb_len]; omega,
      fun hfits hg => ?_⟩
    have hfits0 : self.blocks.val.length < 2 ^ 32 := by
      change s2.val.length < 2 ^ 32 at hfits; rw [hlen_fb, hnb_len] at hfits; omega
    have hg1 := new_block_goodE self hfits0 hg (cont1, s1) nbRun
    have ⟨_, hcont, hblocks⟩ := LiftExcEdge.new_block_row nbRun hfits0
    have hcontU : ∃ blk, s1.blocks.val[cont1.val]? = some blk ∧ blk.term = .Unreachable :=
      ⟨LiftExcEdge.newRow cont1, by rw [hblocks, hcont]; simp, rfl⟩
    have hneq : ∀ c, s1.cur = some c → c.val ≠ cont1.val := by
      intro c hc
      have hcurEq : s1.cur = self.cur := by
        unfold FnLift.new_block at nbRun
        simp only [lift, bind_ok] at nbRun
        obtain ⟨_, _, nbRun⟩ := (bind_eq_ok _ _ _).mp nbRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective nbRun)
        rfl
      rw [hcurEq] at hc
      obtain ⟨blk0, hblk0, _⟩ := hg.2.1 c hc
      have hlt : c.val < self.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk0).1
      omega
    exact (finish_branch_goodE s1 cond cont1 eb eargs hcontU hneq fbRun).2 hg1

/-- `FnLift.test` preserves `GoodE` and grows `blocks.val.length`. -/
theorem test_goodE {m : beam.BeamModule} (self : FnLift) (input : LiftInput)
    (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId) (fail_lab : U32) (idx : Usize)
    {res : core.result.Result Unit beamc_core.CompileError} {after : FnLift}
    (run : FnLift.test self input op args fail_lab idx = ok (res, after)) :
    self.blocks.val.length ≤ after.blocks.val.length ∧
    (after.blocks.val.length < 2 ^ 32 → GoodE m self → GoodE m after) := by
  unfold FnLift.test at run
  obtain ⟨⟨c, s1⟩, pRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have hlen1 : s1.blocks.val.length = self.blocks.val.length := by
    unfold FnLift.prim1 at pRun
    obtain ⟨⟨_, s1a⟩, nv, pRun⟩ := (bind_eq_ok _ _ _).mp pRun
    have hna : s1a.blocks = self.blocks := by
      unfold FnLift.new_val at nv
      obtain ⟨_, _, nv⟩ := (bind_eq_ok _ _ _).mp nv
      obtain ⟨_, _, nv⟩ := (bind_eq_ok _ _ _).mp nv
      simp only [lift, bind_ok] at nv
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective nv); rfl
    obtain ⟨_, _, pRun⟩ := (bind_eq_ok _ _ _).mp pRun
    obtain ⟨s1b, em, pRun⟩ := (bind_eq_ok _ _ _).mp pRun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective pRun)
    rw [emit_blocks_len s1a s1b _ em, hna]
  obtain ⟨hle, hbg⟩ := branch_on_goodE s1 input c fail_lab idx run
  exact ⟨by omega, fun hfits hg => hbg hfits (prim1_goodE self op args ssa.ValType.Bool none (edgeOk_none _ _) hg (c, s1) pRun)⟩

/-- `FnLift.prim0` preserves `blocks.val.length`. -/
theorem prim0_blocks_len (self after : FnLift) (op : ssa.PrimOp)
    (args : alloc.vec.Vec ssa.ValId) (fail : Option ssa.BlockId)
    (run : FnLift.prim0 self op args fail = ok after) :
    after.blocks.val.length = self.blocks.val.length := by
  unfold FnLift.prim0 at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  exact emit_blocks_len self after _ run

/-- `FnLift.prim1` preserves `blocks.val.length`. -/
theorem prim1_blocks_len (self after : FnLift) (op : ssa.PrimOp)
    (args : alloc.vec.Vec ssa.ValId) (t : ssa.ValType) (fail : Option ssa.BlockId) {d : ssa.ValId}
    (run : FnLift.prim1 self op args t fail = ok (d, after)) :
    after.blocks.val.length = self.blocks.val.length := by
  unfold FnLift.prim1 at run
  obtain ⟨⟨_, s1⟩, nv, run⟩ := (bind_eq_ok _ _ _).mp run
  have hna : s1.blocks = self.blocks := by
    unfold FnLift.new_val at nv
    obtain ⟨_, _, nv⟩ := (bind_eq_ok _ _ _).mp nv
    obtain ⟨_, _, nv⟩ := (bind_eq_ok _ _ _).mp nv
    simp only [lift, bind_ok] at nv
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective nv); rfl
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨s2, em, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  rw [emit_blocks_len s1 s2 _ em, hna]

/-- `FnLift.write` preserves `blocks.val.length`. -/
theorem write_blocks_len (self after : FnLift) (input : LiftInput) (a : beam.BeamArg)
    (v : ssa.ValId) (idx : Usize) {r : core.result.Result Unit beamc_core.CompileError}
    (run : FnLift.write self input a v idx = ok (r, after)) :
    after.blocks.val.length = self.blocks.val.length := by
  unfold FnLift.write at run
  obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | none =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); rfl
  | some _ =>
    dsimp only at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); rfl

/-- `FnLift.exc_edge` never shrinks `blocks.val.length`. -/
theorem exc_edge_len_le {state after : FnLift} {input : LiftInput} {idx : Usize}
    {res : core.result.Result (Option ssa.BlockId) beamc_core.CompileError}
    (run : FnLift.exc_edge state input idx = ok (res, after)) :
    state.blocks.val.length ≤ after.blocks.val.length := by
  have htr : ∀ (x y : FnLift) lab {r},
      FnLift.trampoline x input lab idx = ok (r, y) → x.blocks.val.length ≤ y.blocks.val.length := by
    intro x y lab r rtr
    unfold FnLift.trampoline at rtr
    obtain ⟨rt, _, rtr⟩ := (bind_eq_ok _ _ _).mp rtr
    cases rt with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok] at rtr
      obtain ⟨_, rfl⟩ := rtr; exact Nat.le_refl _
    | Ok _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at rtr
      obtain ⟨⟨t, s1⟩, rnb, rtr⟩ := (bind_eq_ok _ _ _).mp rtr
      obtain ⟨_, _, rtr⟩ := (bind_eq_ok _ _ _).mp rtr
      obtain ⟨⟨_, _⟩, idxR, rtr⟩ := (bind_eq_ok _ _ _).mp rtr
      unfold alloc.vec.Vec.index_mut_usize at idxR
      obtain ⟨_, _, idxR⟩ := (bind_eq_ok _ _ _).mp idxR
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective idxR)
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtr)
      have := new_block_blocks_len x s1 rnb
      simp only [alloc.vec.Vec.set_val_eq, List.length_set]; omega
  cases he : state.hstack.val with
  | nil =>
    have h := LiftF0Rows.exc_edge_empty state input idx he
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective (h.symm.trans run))
    exact Nat.le_refl _
  | cons _ _ =>
    unfold FnLift.exc_edge at run
    simp only [alloc.vec.Vec.is_empty, bind_ok] at run
    have hne : decide (state.hstack.length = 0) = false := by simp [alloc.vec.Vec.length, he]
    rw [hne] at run
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, lab, is_catch⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [uncurry_apply_pair] at run
    cases is_catch
    · simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨⟨made', s1⟩, trRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have hle := htr state s1 lab trRun
      cases made' with
      | Ok _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        obtain ⟨_, rfl⟩ := run; exact hle
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at run
        obtain ⟨_, rfl⟩ := run; exact hle
    · simp only [↓reduceIte] at run
      obtain ⟨res0, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases res0 with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at run
        obtain ⟨_, rfl⟩ := run; exact Nat.le_refl _
      | Ok _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        split at run
        · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact Nat.le_refl _
        · obtain ⟨⟨t, s1⟩, rnb, run⟩ := (bind_eq_ok _ _ _).mp run
          have h1 := new_block_blocks_len state s1 rnb
          obtain ⟨⟨_, s2⟩, nv, run⟩ := (bind_eq_ok _ _ _).mp run
          have h2 : s2.blocks = s1.blocks := by
            unfold FnLift.new_val at nv
            obtain ⟨_, _, nv⟩ := (bind_eq_ok _ _ _).mp nv
            obtain ⟨_, _, nv⟩ := (bind_eq_ok _ _ _).mp nv
            simp only [lift, bind_ok] at nv
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective nv); rfl
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨s3, em, run⟩ := (bind_eq_ok _ _ _).mp run
          have h3 : s3.blocks.val.length = s2.blocks.val.length := by
            unfold FnLift.emit_in at em
            simp only [lift, bind_ok] at em
            obtain ⟨⟨_, _⟩, idxR, em⟩ := (bind_eq_ok _ _ _).mp em
            obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ idxR
            obtain ⟨_, _, em⟩ := (bind_eq_ok _ _ _).mp em
            obtain rfl := Result.ok_injective em
            simp [alloc.vec.Vec.set_val_eq]
          obtain ⟨r1, _, run⟩ := (bind_eq_ok _ _ _).mp run
          cases r1 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_ok] at run
            obtain ⟨_, rfl⟩ := run
            rw [h3, h2, h1]; omega
          | Ok _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨⟨_, _⟩, idxR, run⟩ := (bind_eq_ok _ _ _).mp run
            unfold alloc.vec.Vec.index_mut_usize at idxR
            obtain ⟨_, _, idxR⟩ := (bind_eq_ok _ _ _).mp idxR
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective idxR)
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
            simp only [alloc.vec.Vec.set_val_eq, List.length_set]
            rw [h3, h2, h1]; omega

/-- `FnLift.exc_edge` preserves `GoodE`, `EdgeOk`, and grows `blocks.val.length`. -/
theorem exc_edge_goodE_len {state after : FnLift} {input : LiftInput} {idx : Usize}
    {val : Option ssa.BlockId}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (run : FnLift.exc_edge state input idx = ok (.Ok val, after)) :
    state.blocks.val.length ≤ after.blocks.val.length ∧
    (after.blocks.val.length < 2 ^ 32 → GoodE input.m state →
      GoodE input.m after ∧ EdgeOk input.m after val) := by
  have hle := exc_edge_len_le run
  exact ⟨hle, fun hfits hg => exc_edge_goodE code (by omega) hg run⟩

end BeamcProofs.Top.NarrowTryBsMatch
