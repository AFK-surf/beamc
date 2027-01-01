import BeamcProofs.Top.NarrowRowsBase

/-!
# Unconditional `NInstrLoose` / `NTermLoose` preservation for `FnLift` helpers

Mirrors `LiftNarrowRowsData`: every instruction helper called by `FnLift.lift_instr` on
`Certified` modules (excluding `lift_named_call` opcodes `{4,5,6,7,8,78}` and
`lift_apply_or_make_fun` opcode `171`, handled directly in `NarrowRowsAll`, and `lift_receive`
opcodes `{20..26}`, excluded by `Certified`) preserves `NGoodLoose` unconditionally.
-/

namespace BeamcProofs.Top.NarrowRowsBase.WorkerN

set_option maxRecDepth 2048
set_option maxHeartbeats 3000000

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Top.NarrowRowsBase

theorem init_y_nil_loop.body (n : U32) (self : FnLift) (y : U32) :
    HoldsN (FnLift.init_y_nil_loop.body n self y)
      (flowGoodN (fun cursor => NGoodLoose cursor.1) NGoodLoose) (NGoodLoose self) := by
  unfold FnLift.init_y_nil_loop.body
  refine holdsN_ite (fun _ => ?_) (fun _ => holdsN_ok id)
  refine holdsN_ite (fun _ => ?_) (fun _ => holdsN_ok id)
  refine holdsN_bind_mid (new_val self ssa.ValType.Term) fun ⟨d, s1⟩ _ =>
    holdsN_bind_mid (emit s1 (ssa.SsaInstr.ConstNil d) (by trivial)) fun s2 _ =>
      holdsN_bind fun _ _ _ => holdsN_bind fun _ _ _ =>
        holdsN_bind fun _ _ _ => holdsN_bind fun _ _ _ => holdsN_ok id

theorem init_y_nil_loop (self : FnLift) (n : U32) (y : U32) :
    HoldsN (FnLift.init_y_nil_loop self n y) NGoodLoose (NGoodLoose self) := by
  unfold FnLift.init_y_nil_loop
  refine holdsN_loop (cursor := fun (cursor : FnLift × U32) => NGoodLoose cursor.1) ?_
  rintro ⟨x0, x1⟩; exact init_y_nil_loop.body n x0 x1

theorem init_y_nil (self : FnLift) (n : U32) :
    HoldsN (FnLift.init_y_nil self n) NGoodLoose (NGoodLoose self) := by
  unfold FnLift.init_y_nil; exact init_y_nil_loop self n 0#u32

theorem kill_y_loop.body (self : FnLift) (y : U32) :
    HoldsN (FnLift.kill_y_loop.body self y)
      (flowGoodN (fun cursor => NGoodLoose cursor.1) stackLoopGoodN) (NGoodLoose self) := by
  intro okS out run
  unfold FnLift.kill_y_loop.body at run
  dsimp only at run
  split at run
  · simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    exact ⟨okS.1, recvInv_of_blocks_vt okS.2 rfl rfl rfl⟩
  · obtain rfl := Result.ok_injective run
    exact okS.1

theorem kill_y_loop (self : FnLift) (y : U32) :
    HoldsN (FnLift.kill_y_loop self y) stackLoopGoodN (NGoodLoose self) := by
  unfold FnLift.kill_y_loop
  refine holdsN_loop (cursor := fun (cursor : FnLift × U32) => NGoodLoose cursor.1) ?_
  rintro ⟨x0, x1⟩; exact kill_y_loop.body x0 x1

theorem kill_y (self : FnLift) :
    HoldsN (FnLift.kill_y self) NGoodLoose (NGoodLoose self) := by
  intro okS out run
  unfold FnLift.kill_y at run
  obtain ⟨_, hloop, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  unfold FnLift.kill_y_loop at hloop
  exact BeamcProofs.Opt.Escape.loop_success _
    (fun (cursor : FnLift × U32) => cursor.1.blocks = self.blocks ∧ cursor.1.cur = self.cur ∧ cursor.1.val_types = self.val_types)
    (fun r => r.2.2.2.2.2.2.2.2.2.2.2.2.1 = self.blocks ∧ r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = self.cur ∧ r.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = self.val_types)
    (by
      rintro ⟨cur, j⟩ next kept step
      unfold FnLift.kill_y_loop.body at step
      dsimp only at step
      split at step
      · simp only [lift, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := ControlFlow.cont.inj (Result.ok_injective step)
        exact kept
      · cases Result.ok_injective step)
    (by
      rintro ⟨cur, j⟩ res kept step
      unfold FnLift.kill_y_loop.body at step
      dsimp only at step
      split at step
      · simp only [lift, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
        exact kept)
    _ _ ⟨rfl, rfl, rfl⟩ hloop |> fun ⟨hb, hc, hv⟩ =>
    ⟨by change NRowsLoose _; rw [hb]; exact okS.1, recvInv_of_blocks_vt okS.2 hb hc hv⟩

theorem lift_init_yregs_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (idx : Usize) (l : Slice beam.BeamArg) (self : FnLift)
    (k : Usize) :
    HoldsN (FnLift.lift_init_yregs_loop.body s a bm mc s1 idx l self k)
      (flowGoodN (fun cursor => NGoodLoose cursor.1) (fun out => NGoodLoose out.2)) (NGoodLoose self) := by
  unfold FnLift.lift_init_yregs_loop.body
  refine holdsN_ite (fun _ => ?_) (fun _ => holdsN_ok id)
  refine holdsN_bind_mid (new_val self ssa.ValType.Term) fun ⟨d, s1'⟩ _ =>
    holdsN_bind_mid (emit s1' (ssa.SsaInstr.ConstNil d) (by trivial)) fun s2 _ =>
      holdsN_bind fun _ ba _ =>
        holdsN_bind_mid (write s2 { atoms := s, extra := a, m := bm, mc := mc, lits := s1 } ba d idx)
          fun ⟨r, s3⟩ _ => ?_
  intro ok3 out run
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run; exact ok3
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run; exact ok3

theorem lift_init_yregs_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize)
    (bm : beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (idx : Usize)
    (l : Slice beam.BeamArg) (k : Usize) :
    HoldsN (FnLift.lift_init_yregs_loop self s a bm mc s1 idx l k)
      (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_init_yregs_loop
  refine holdsN_loop (cursor := fun (cursor : FnLift × Usize) => NGoodLoose cursor.1) ?_
  rintro ⟨x0, x1⟩; exact lift_init_yregs_loop.body s a bm mc s1 idx l x0 x1

theorem lift_init_yregs (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (idx : Usize) :
    HoldsN (FnLift.lift_init_yregs self input a idx) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_init_yregs; narrow_effects

theorem apply_hstack (self : FnLift) (input : LiftInput) (idx : Usize) :
    HoldsN (FnLift.apply_hstack self input idx) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  intro okS out run
  unfold FnLift.apply_hstack at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨fits, st1⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases fits
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, eq⟩ := Prod.mk.inj (Result.ok_injective run)
    rw [← eq]; exact okS
  · obtain ⟨_, eq⟩ := Prod.mk.inj (Result.ok_injective run)
    rw [← eq]; exact okS

theorem raise_error (self : FnLift) (input : LiftInput) (reason : ssa.ValId) («at» : Usize) :
    HoldsN (FnLift.raise_error self input reason «at») (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.raise_error; narrow_effects

theorem raise_tagged (self : FnLift) (input : LiftInput) (tag_atom : U32) (a : beam.BeamArg) («at» : Usize) :
    HoldsN (FnLift.raise_tagged self input tag_atom a «at») (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.raise_tagged; narrow_effects

theorem lift_exception (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    HoldsN (FnLift.lift_exception self input a op idx) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  intro okS' out' h
  have hclear_blocks : ∀ {o : Option U32} {s1 : FnLift},
      (match o with
       | none => ok self
       | some r => do
         let i ← lift (UScalar.cast UScalarTy.Usize r)
         let (_, index_mut_back) ← alloc.vec.Vec.index_mut
           (core.slice.index.SliceIndexUsizeSlice (Option ssa.ValId)) self.regs i
         ok { self with regs := index_mut_back none }) = ok s1 →
      s1.blocks = self.blocks ∧ s1.cur = self.cur ∧ s1.val_types = self.val_types := by
    intro o s1 hc
    cases o with
    | none => obtain rfl := Result.ok_injective hc; exact ⟨rfl, rfl, rfl⟩
    | some _ =>
      obtain ⟨_, _, hc⟩ := (bind_eq_ok _ _ _).mp hc
      obtain ⟨⟨_, _⟩, _, hc⟩ := (bind_eq_ok _ _ _).mp hc
      obtain rfl := Result.ok_injective hc
      exact ⟨rfl, rfl, rfl⟩
  have hrec : HoldsN (FnLift.lift_exception self input a op idx) (fun out => NGoodLoose out.2)
      (NGoodLoose self) := by
    unfold FnLift.lift_exception
    narrow_effects
    all_goals (
      apply holdsN_ok; intro _
      obtain ⟨hblk, hcur, hvt⟩ := hclear_blocks (by assumption)
      have hres : ∃ (r : core.result.Result Unit beamc_core.CompileError) (s2 : FnLift), _ = ok (r, s2) :=
        ⟨_, _, by assumption⟩
      rcases hres with ⟨r, s2, hr⟩
      have ok2 : NGoodLoose s2 := apply_hstack _ input idx
        ⟨show NRowsLoose _ by rw [hblk]; exact okS'.1,
          recvInv_of_blocks_vt okS'.2 hblk hcur hvt⟩ (r, s2) hr
      first
      | exact ok2
      | (have heq : (r, s2) = (_, _) := Result.ok_injective (by simp only [hr] at *; assumption)
         exact (congrArg Prod.snd heq) ▸ ok2)
      | (have heq : (r, s2) = (_, _) := Result.ok_injective (by simp only [hr] at *; assumption)
         obtain ⟨_, h2⟩ := Prod.mk.inj heq
         rw [h2] at ok2
         have ok3 := WorkerN.new_val _ _ ok2 _ (by assumption)
         have ok4 := WorkerN.new_val _ _ ok3 _ (by assumption)
         have ok5 := WorkerN.new_val _ _ ok4 _ (by assumption)
         have ok6 := WorkerN.emit _ _ (MadeN.get_exception_instr (by assumption)) (by
           have h := (by assumption : ssa.lift.get_exception_instr _ _ _ = ok _)
           unfold ssa.lift.get_exception_instr at h
           obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
           obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
           obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
           obtain rfl := Result.ok_injective h
           intro _ _ heq; cases heq) (by
           have h := (by assumption : ssa.lift.get_exception_instr _ _ _ = ok _)
           unfold ssa.lift.get_exception_instr at h
           obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
           obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
           obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
           obtain rfl := Result.ok_injective h
           intro _ _ heq; cases heq) (MadeN.get_exception_instr_notFloat (by assumption)) ok5 _ (by assumption)
         have h7 : ∃ s7 : FnLift, FnLift.clobber_x _ = ok s7 := ⟨_, by assumption⟩
         rcases h7 with ⟨s7, h7⟩
         have hcl := WorkerN.clobber_x _ ok6 s7 h7
         have hEq : s7 = _ := Result.ok_injective (by simp only [h7] at *; assumption)
         rw [hEq] at hcl; exact hcl))
  exact hrec okS' out' h

theorem lift_stack (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    HoldsN (FnLift.lift_stack self input a op idx) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_stack; narrow_effects

private theorem new_block_terminate_cur_good {s s1 s2 : FnLift} {t : ssa.BlockId} {term : ssa.SsaTerm}
    (hnb : FnLift.new_block s = ok (t, s1))
    (ht : FnLift.terminate s1 term = ok s2)
    (hs : NGoodLoose s)
    (hs2 : NGoodLoose s2) :
    NGoodLoose { s2 with cur := some t } := by
  refine ⟨hs2.1, fun hfit => ⟨(hs2.2 hfit).1, ?_⟩⟩
  intro c hc
  have hce : c = t := Option.some.inj hc.symm
  rw [hce]
  have hfit2 : s2.blocks.val.length < 2 ^ 32 := hfit
  have hlen_nb : s1.blocks.val.length = s.blocks.val.length + 1 := by
    unfold FnLift.new_block at hnb
    simp only [lift, bind_ok] at hnb
    obtain ⟨bs, hp, hnb⟩ := (bind_eq_ok _ _ _).mp hnb
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hnb)
    rw [BeamcProofs.Ssa.push_ok _ _ _ hp, List.length_append, List.length_singleton]
  have hfit0 : s.blocks.val.length < 2 ^ 32 := by
    have hlen_t : s2.blocks.val.length = s1.blocks.val.length := by
      unfold FnLift.terminate at ht
      simp only [lift, bind_ok] at ht
      obtain ⟨⟨b1, o1⟩, tr, ht⟩ := (bind_eq_ok _ _ _).mp ht
      obtain rfl := Result.ok_injective ht
      cases hcur : s1.cur with
      | none =>
        rw [hcur] at tr; simp only [ssa.lift.terminate_block] at tr
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective tr); rfl
      | some c0 =>
        rw [hcur] at tr
        by_cases inside : c0.val < s1.blocks.val.length
        · obtain ⟨actual', done, rows⟩ :=
            BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec s1.blocks.slice c0 term inside
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective (done.symm.trans tr))
          change actual'.val.length = s1.blocks.val.length
          rw [rows, List.length_set]; rfl
        · exfalso
          simp only [ssa.lift.terminate_block, lift, bind_ok] at tr
          obtain ⟨⟨_, _⟩, rd, _⟩ := (bind_eq_ok _ _ _).mp tr
          unfold Slice.index_mut_usize at rd
          obtain ⟨_, idx, _⟩ := (bind_eq_ok _ _ _).mp rd
          obtain ⟨bound, _⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ idx
          rw [BeamcProofs.Ssa.cast_usize] at bound; exact inside bound
    omega
  have hfit1 : s1.blocks.val.length < 2 ^ 32 := by
    have hlen_t : s2.blocks.val.length = s1.blocks.val.length := by
      unfold FnLift.terminate at ht
      simp only [lift, bind_ok] at ht
      obtain ⟨⟨b1, o1⟩, tr, ht⟩ := (bind_eq_ok _ _ _).mp ht
      obtain rfl := Result.ok_injective ht
      cases hcur : s1.cur with
      | none =>
        rw [hcur] at tr; simp only [ssa.lift.terminate_block] at tr
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective tr); rfl
      | some c0 =>
        rw [hcur] at tr
        by_cases inside : c0.val < s1.blocks.val.length
        · obtain ⟨actual', done, rows⟩ :=
            BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec s1.blocks.slice c0 term inside
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective (done.symm.trans tr))
          change actual'.val.length = s1.blocks.val.length
          rw [rows, List.length_set]; rfl
        · exfalso
          simp only [ssa.lift.terminate_block, lift, bind_ok] at tr
          obtain ⟨⟨_, _⟩, rd, _⟩ := (bind_eq_ok _ _ _).mp tr
          unfold Slice.index_mut_usize at rd
          obtain ⟨_, idx, _⟩ := (bind_eq_ok _ _ _).mp rd
          obtain ⟨bound, _⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ idx
          rw [BeamcProofs.Ssa.cast_usize] at bound; exact inside bound
    omega
  have htval : t.val = s.blocks.val.length := by
    unfold FnLift.new_block at hnb
    simp only [lift, bind_ok] at hnb
    obtain ⟨_, _, hnb⟩ := (bind_eq_ok _ _ _).mp hnb
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hnb)
    have h1 : (UScalar.cast UScalarTy.U32 s.blocks.len).val = s.blocks.len.val % 2 ^ 32 := by
      simp [UScalar.cast_val_eq]
    rw [h1]; exact Nat.mod_eq_of_lt hfit0
  have hblk1 : ∃ blk0, s1.blocks.val[t.val]? = some blk0 ∧ blk0.instrs.val = [] := by
    unfold FnLift.new_block at hnb
    simp only [lift, bind_ok] at hnb
    obtain ⟨bs, hp, hnb⟩ := (bind_eq_ok _ _ _).mp hnb
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hnb)
    exact ⟨_, by
      change bs.val[t.val]? = some _
      rw [BeamcProofs.Ssa.push_ok _ _ _ hp, htval, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero], rfl⟩
  obtain ⟨blk0, hblk0, hempty0⟩ := hblk1
  have hs1cur : s1.cur = s.cur := by
    unfold FnLift.new_block at hnb
    simp only [lift, bind_ok] at hnb
    obtain ⟨_, _, hnb⟩ := (bind_eq_ok _ _ _).mp hnb
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hnb); rfl
  have hblk2 : s2.blocks.val[t.val]? = some blk0 := by
    unfold FnLift.terminate at ht
    simp only [lift, bind_ok] at ht
    obtain ⟨⟨b1, o1⟩, tr, ht⟩ := (bind_eq_ok _ _ _).mp ht
    obtain rfl := Result.ok_injective ht
    cases hcur : s1.cur with
    | none =>
      rw [hcur] at tr; simp only [ssa.lift.terminate_block] at tr
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective tr)
      exact hblk0
    | some c0 =>
      rw [hcur] at tr
      by_cases inside : c0.val < s1.blocks.val.length
      · obtain ⟨actual', done, rows⟩ :=
          BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec s1.blocks.slice c0 term inside
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective (done.symm.trans tr))
        have hc0lt : c0.val < s.blocks.val.length := ((hs.2 hfit0).2 c0 (by rwa [← hs1cur])).1
        change actual'.val[t.val]? = some blk0
        rw [rows, List.getElem?_set_ne (by omega : c0.val ≠ t.val)]
        exact hblk0
      · exfalso
        simp only [ssa.lift.terminate_block, lift, bind_ok] at tr
        obtain ⟨⟨_, _⟩, rd, _⟩ := (bind_eq_ok _ _ _).mp tr
        unfold Slice.index_mut_usize at rd
        obtain ⟨_, idx, _⟩ := (bind_eq_ok _ _ _).mp rd
        obtain ⟨bound, _⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ idx
        rw [BeamcProofs.Ssa.cast_usize] at bound; exact inside bound
  refine ⟨by have := (List.getElem?_eq_some_iff.mp hblk2).1; exact this, ?_⟩
  intro blk atK
  have heq : blk = blk0 := Option.some.inj (atK.symm.trans hblk2)
  subst heq
  intro i hi; rw [hempty0] at hi; cases hi

private theorem new_block_fresh_empty {s s1 : FnLift} {t : ssa.BlockId}
    (fits : s.blocks.val.length < 2 ^ 32)
    (hnb : FnLift.new_block s = ok (t, s1)) :
    t.val = s.blocks.val.length ∧
    s1.cur = s.cur ∧
    s1.blocks.val.length = s.blocks.val.length + 1 ∧
    (∀ i, i < s.blocks.val.length → s1.blocks.val[i]? = s.blocks.val[i]?) ∧
    ∃ blk0, s1.blocks.val[t.val]? = some blk0 ∧ blk0.instrs.val = [] := by
  unfold FnLift.new_block at hnb
  simp only [lift, bind_ok] at hnb
  obtain ⟨bs, hp, hnb⟩ := (bind_eq_ok _ _ _).mp hnb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnb)
  have hval := BeamcProofs.Ssa.push_ok _ _ _ hp
  have htval : (UScalar.cast UScalarTy.U32 s.blocks.len).val = s.blocks.val.length := by
    have h1 : (UScalar.cast UScalarTy.U32 s.blocks.len).val = s.blocks.len.val % 2 ^ 32 := by
      simp [UScalar.cast_val_eq]
    rw [h1]; exact Nat.mod_eq_of_lt fits
  exact ⟨htval, rfl, by rw [hval, List.length_append, List.length_singleton],
    fun i hi => by rw [hval, List.getElem?_append_left hi],
    _, by rw [htval, hval, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero], rfl⟩

private theorem terminate_blocks_frame {s s' : FnLift} {t : ssa.SsaTerm}
    (ht : FnLift.terminate s t = ok s') :
    s'.blocks.val.length = s.blocks.val.length ∧
    ∀ k, (∀ c, s.cur = some c → k ≠ c.val) → s'.blocks.val[k]? = s.blocks.val[k]? := by
  unfold FnLift.terminate at ht
  simp only [lift, bind_ok] at ht
  obtain ⟨⟨b1, o1⟩, tr, ht⟩ := (bind_eq_ok _ _ _).mp ht
  obtain rfl := Result.ok_injective ht
  cases hcur : s.cur with
  | none =>
    rw [hcur] at tr; simp only [ssa.lift.terminate_block] at tr
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective tr)
    exact ⟨rfl, fun _ _ => rfl⟩
  | some c0 =>
    rw [hcur] at tr
    by_cases inside : c0.val < s.blocks.val.length
    · obtain ⟨actual', done, rows⟩ :=
        BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec s.blocks.slice c0 t inside
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective (done.symm.trans tr))
      refine ⟨by change actual'.val.length = _; rw [rows, List.length_set]; rfl, ?_⟩
      intro k hk
      change actual'.val[k]? = _
      rw [rows, List.getElem?_set_ne (Ne.symm (hk c0 rfl))]; rfl
    · exfalso
      simp only [ssa.lift.terminate_block, lift, bind_ok] at tr
      obtain ⟨⟨_, _⟩, rd, _⟩ := (bind_eq_ok _ _ _).mp tr
      unfold Slice.index_mut_usize at rd
      obtain ⟨_, idx, _⟩ := (bind_eq_ok _ _ _).mp rd
      obtain ⟨bound, _⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ idx
      rw [BeamcProofs.Ssa.cast_usize] at bound; exact inside bound

private theorem new_block2_terminate2_cur_good {s0 s1 s2 v v2 : FnLift} {t1 t2 : ssa.BlockId}
    {br tc : ssa.SsaTerm}
    (htc : FnLift.terminate { v with cur := some t1 } tc = ok v2)
    (htb : FnLift.terminate s2 br = ok v)
    (hn2 : FnLift.new_block s1 = ok (t2, s2))
    (hn1 : FnLift.new_block s0 = ok (t1, s1))
    (hs0 : NGoodLoose s0)
    (hbr : NTermLoose br) (htc_ok : NTermLoose tc) :
    NGoodLoose { v2 with cur := some t2 } := by
  have hs1 := WorkerN.new_block s0 hs0 _ hn1
  have hs2 := WorkerN.new_block s1 hs1 _ hn2
  have hv := WorkerN.terminate s2 br hbr hs2 _ htb
  have hf := terminate_blocks_frame htc
  have hfb := terminate_blocks_frame htb
  have hl1 : s1.blocks.val.length = s0.blocks.val.length + 1 := by
    unfold FnLift.new_block at hn1; simp only [lift, bind_ok] at hn1
    obtain ⟨bs, hp, hn1⟩ := (bind_eq_ok _ _ _).mp hn1
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hn1)
    rw [BeamcProofs.Ssa.push_ok _ _ _ hp, List.length_append, List.length_singleton]
  have hl2 : s2.blocks.val.length = s1.blocks.val.length + 1 := by
    unfold FnLift.new_block at hn2; simp only [lift, bind_ok] at hn2
    obtain ⟨bs, hp, hn2⟩ := (bind_eq_ok _ _ _).mp hn2
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hn2)
    rw [BeamcProofs.Ssa.push_ok _ _ _ hp, List.length_append, List.length_singleton]
  have hv_t1_rec : RecvInv { v with cur := some t1 } := by
    intro hfit
    have hfit2 : s2.blocks.val.length < 2 ^ 32 := by
      change v.blocks.val.length < 2 ^ 32 at hfit; rw [hfb.1] at hfit; exact hfit
    have hfit1 : s1.blocks.val.length < 2 ^ 32 := by omega
    have hfit0 : s0.blocks.val.length < 2 ^ 32 := by omega
    obtain ⟨ht1val, hs1cur, _, _, blk1, hblk1, hempty1⟩ := new_block_fresh_empty hfit0 hn1
    obtain ⟨_, hs2cur, _, hkeep2, _, _, _⟩ := new_block_fresh_empty hfit1 hn2
    have hblk1_s2 : s2.blocks.val[t1.val]? = some blk1 := by
      rw [hkeep2 t1.val (by omega)]; exact hblk1
    have hblk1_v : v.blocks.val[t1.val]? = some blk1 := by
      rw [hfb.2 t1.val (fun c hc => by
        have hcur0 : s0.cur = some c := by rw [← hs1cur, ← hs2cur]; exact hc
        have hlt : c.val < s0.blocks.val.length := ((hs0.2 hfit0).2 c hcur0).1
        omega)]; exact hblk1_s2
    refine ⟨(hv.2 hfit).1, fun c hc => ?_⟩
    obtain rfl := Option.some.inj hc.symm
    refine ⟨(List.getElem?_eq_some_iff.mp hblk1_v).1, fun blk hb => ?_⟩
    obtain rfl := Option.some.inj (hb.symm.trans hblk1_v)
    intro i hi; rw [hempty1] at hi; cases hi
  have hafter := WorkerN.terminate { v with cur := some t1 } tc htc_ok ⟨hv.1, hv_t1_rec⟩ _ htc
  refine ⟨hafter.1, fun hfit => ?_⟩
  have hfit2 : s2.blocks.val.length < 2 ^ 32 := by
    change v2.blocks.val.length < 2 ^ 32 at hfit; rw [hf.1, hfb.1] at hfit; exact hfit
  have hfit1 : s1.blocks.val.length < 2 ^ 32 := by omega
  have hfit0 : s0.blocks.val.length < 2 ^ 32 := by omega
  obtain ⟨ht1val, hs1cur, _, _, _, _, _⟩ := new_block_fresh_empty hfit0 hn1
  obtain ⟨ht2val, hs2cur, _, _, blk2, hblk2, hempty2⟩ := new_block_fresh_empty hfit1 hn2
  have hblk2_v : v.blocks.val[t2.val]? = some blk2 := by
    rw [hfb.2 t2.val (fun c hc => by
      have hcur0 : s0.cur = some c := by rw [← hs1cur, ← hs2cur]; exact hc
      have hlt : c.val < s0.blocks.val.length := ((hs0.2 hfit0).2 c hcur0).1
      omega)]; exact hblk2
  have hblk2_end : v2.blocks.val[t2.val]? = some blk2 := by
    rw [hf.2 t2.val (fun c hc => by obtain rfl := Option.some.inj hc.symm; omega)]; exact hblk2_v
  refine ⟨(hafter.2 hfit).1, fun c hc => ?_⟩
  obtain rfl := Option.some.inj hc.symm
  refine ⟨(List.getElem?_eq_some_iff.mp hblk2_end).1, fun blk hb => ?_⟩
  obtain rfl := Option.some.inj (hb.symm.trans hblk2_end)
  intro i hi; rw [hempty2] at hi; cases hi

theorem lift_nif_start (self : FnLift) (input : LiftInput) (idx : Usize) :
    HoldsN (FnLift.lift_nif_start self input idx) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_nif_start
  narrow_effects
  intro _ out run
  obtain ⟨_, houtEq⟩ := Prod.mk.inj (Result.ok_injective run)
  rw [← houtEq]
  apply new_block2_terminate2_cur_good
  · assumption
  · assumption
  · assumption
  · assumption
  · have h5 := WorkerN.const_atom_g self _ (by assumption) _ (by assumption)
    have h4 := WorkerN.const_atom_g _ _ h5 _ (by assumption)
    have h3 := WorkerN.const_small _ _ h4 _ (by assumption)
    have h2 := WorkerN.new_val _ _ h3 _ (by assumption)
    exact WorkerN.emit _ (ssa.SsaInstr.Prim _ .NifStart _ none) (by trivial) (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro _ _ h; cases h) h2 _ (by assumption)
  · trivial
  · trivial

theorem lift_metadata (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    HoldsN (FnLift.lift_metadata self input a op idx) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_metadata; narrow_effects

theorem lift_data (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    HoldsN (FnLift.lift_data self input a op idx) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_data; narrow_effects

theorem lift_bs_segment (self : FnLift) (input : LiftInput) (l : Slice beam.BeamArg) (k : Usize)
    (args : alloc.vec.Vec ssa.ValId) (idx : Usize) :
    HoldsN (FnLift.lift_bs_segment self input l k args idx) (fun out => NGoodLoose out.2.1) (NGoodLoose self) := by
  unfold FnLift.lift_bs_segment; narrow_effects

theorem lift_bs_segments_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (idx : Usize)
    (self : FnLift) (segments : alloc.vec.Vec ssa.BsSegment) (args : alloc.vec.Vec ssa.ValId) (k : Usize) :
    HoldsN (FnLift.lift_bs_segments_loop.body s a bm mc s1 entries idx self segments args k)
      (flowGoodN (fun cursor => NGoodLoose cursor.1) (fun out => NGoodLoose out.2)) (NGoodLoose self) := by
  unfold FnLift.lift_bs_segments_loop.body; narrow_effects

theorem lift_bs_segments_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize)
    (bm : beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg)
    (idx : Usize) (segments : alloc.vec.Vec ssa.BsSegment) (args : alloc.vec.Vec ssa.ValId) (k : Usize) :
    HoldsN (FnLift.lift_bs_segments_loop self s a bm mc s1 entries idx segments args k)
      (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_bs_segments_loop
  refine holdsN_loop (cursor := fun (cursor : FnLift × (alloc.vec.Vec ssa.BsSegment) × (alloc.vec.Vec
    ssa.ValId) × Usize) => NGoodLoose cursor.1) ?_
  rintro ⟨x0, x1, x2, x3⟩
  exact lift_bs_segments_loop.body s a bm mc s1 entries idx x0 x1 x2 x3

theorem lift_bs_segments (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg) (idx : Usize) :
    HoldsN (FnLift.lift_bs_segments self input entries idx) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_bs_segments; narrow_effects

theorem lift_bs_create (self : FnLift) (input : LiftInput) (idx : Usize) :
    HoldsN (FnLift.lift_bs_create self input idx) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_bs_create; narrow_effects

theorem lift_bs_match_command (self : FnLift) (input : LiftInput) (l : Slice beam.BeamArg) (k : Usize)
    (ctx_v : ssa.ValId) (fail_lab : U32) (idx : Usize) :
    HoldsN (FnLift.lift_bs_match_command self input l k ctx_v fail_lab idx)
      (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_bs_match_command; narrow_effects

theorem lift_bs_match_loop.body (s : Slice String) (a : Array U32 7#usize) (s1 : String)
    (v : alloc.vec.Vec String) (v1 : alloc.vec.Vec beam.ExportEntry) (v2 : alloc.vec.Vec beam.ImportEntry)
    (v3 : alloc.vec.Vec beam.FunEntry) (v4 : alloc.vec.Vec (alloc.vec.Vec U8))
    (v5 : alloc.vec.Vec beam.NativeRecordDef) (v6 : alloc.vec.Vec beam.LineEntry)
    (v7 : alloc.vec.Vec U8) (v8 : alloc.vec.Vec beam.BeamInstr) (i : U32) (i1 : U32) (i2 : U32)
    (v9 : alloc.vec.Vec beam.ExportEntry) (v10 : alloc.vec.Vec U8) (v11 : alloc.vec.Vec String)
    (v12 : alloc.vec.Vec U8) (v13 : alloc.vec.Vec U8) (v14 : alloc.vec.Vec U8)
    (o : Option (U32 × U32)) (v15 : alloc.vec.Vec (U32 × U32)) (i3 : U32) (mc : ssa.program.ModCtx)
    (s2 : Slice ssa.LitNode) (idx : Usize) (fail_lab : U32) (ctx_v : ssa.ValId) (l : Slice beam.BeamArg)
    (self : FnLift) (k : Usize) :
    HoldsN (FnLift.lift_bs_match_loop.body s a s1 v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13
      v14 o v15 i3 mc s2 idx fail_lab ctx_v l self k)
      (flowGoodN (fun cursor => NGoodLoose cursor.1) (fun out => NGoodLoose out.2)) (NGoodLoose self) := by
  unfold FnLift.lift_bs_match_loop.body; narrow_effects

theorem lift_bs_match_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize) (s1 : String)
    (v : alloc.vec.Vec String) (v1 : alloc.vec.Vec beam.ExportEntry) (v2 : alloc.vec.Vec beam.ImportEntry)
    (v3 : alloc.vec.Vec beam.FunEntry) (v4 : alloc.vec.Vec (alloc.vec.Vec U8))
    (v5 : alloc.vec.Vec beam.NativeRecordDef) (v6 : alloc.vec.Vec beam.LineEntry)
    (v7 : alloc.vec.Vec U8) (v8 : alloc.vec.Vec beam.BeamInstr) (i : U32) (i1 : U32) (i2 : U32)
    (v9 : alloc.vec.Vec beam.ExportEntry) (v10 : alloc.vec.Vec U8) (v11 : alloc.vec.Vec String)
    (v12 : alloc.vec.Vec U8) (v13 : alloc.vec.Vec U8) (v14 : alloc.vec.Vec U8)
    (o : Option (U32 × U32)) (v15 : alloc.vec.Vec (U32 × U32)) (i3 : U32) (mc : ssa.program.ModCtx)
    (s2 : Slice ssa.LitNode) (idx : Usize) (fail_lab : U32) (ctx_v : ssa.ValId) (l : Slice beam.BeamArg)
    (k : Usize) :
    HoldsN (FnLift.lift_bs_match_loop self s a s1 v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13
      v14 o v15 i3 mc s2 idx fail_lab ctx_v l k)
      (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_bs_match_loop
  refine holdsN_loop (cursor := fun (cursor : FnLift × Usize) => NGoodLoose cursor.1) ?_
  rintro ⟨x0, x1⟩
  exact lift_bs_match_loop.body s a s1 v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13 v14 o v15 i3 mc s2
    idx fail_lab ctx_v l x0 x1

theorem lift_bs_match (self : FnLift) (input : LiftInput) (idx : Usize) :
    HoldsN (FnLift.lift_bs_match self input idx) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_bs_match; narrow_effects

theorem lift_bs_get_binary_all (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (idx : Usize) :
    HoldsN (FnLift.lift_bs_get_binary_all self input a idx) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_bs_get_binary_all; narrow_effects

theorem lift_bitstring (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    HoldsN (FnLift.lift_bitstring self input a op idx) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_bitstring; narrow_effects

theorem lift_fun_call (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize)
    (b : Usize) :
    HoldsN (FnLift.lift_fun_call self input a op idx b) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_fun_call
  narrow_effects
  all_goals first
    | (intro hp out run; obtain ⟨_, houtEq⟩ := Prod.mk.inj (Result.ok_injective run);
       rw [← houtEq];
       have hrc := FinishN.finish_tail_call_recv _ _ _ hp.2 (by assumption);
       have hnr := FinishN.finish_tail_call_nondirect _ _ (ssa.lift.CallTarget.Closure _) _ (by intro _ h; cases h) hp.1 (_, _) (by assumption);
       exact And.intro hnr hrc)

theorem lift_select_comparison (self : FnLift) (input : LiftInput) (value : ssa.ValId) (key : beam.BeamArg)
    (target : beam.BeamArg) (idx : Usize) :
    HoldsN (FnLift.lift_select_comparison self input value key target idx)
      (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_select_comparison
  narrow_effects
  exact holdsN_ok fun h => new_block_terminate_cur_good (by assumption) (by assumption) (by assumption) h

theorem lift_select_fallback_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (value : ssa.ValId) (entries : Slice beam.BeamArg)
    (idx : Usize) (self : FnLift) (k : Usize) :
    HoldsN (FnLift.lift_select_fallback_loop.body s a bm mc s1 value entries idx self k)
      (flowGoodN (fun cursor => NGoodLoose cursor.1) (fun out => NGoodLoose out.2)) (NGoodLoose self) := by
  unfold FnLift.lift_select_fallback_loop.body; narrow_effects

theorem lift_select_fallback_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize)
    (bm : beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (value : ssa.ValId)
    (entries : Slice beam.BeamArg) (idx : Usize) (k : Usize) :
    HoldsN (FnLift.lift_select_fallback_loop self s a bm mc s1 value entries idx k)
      (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_select_fallback_loop
  refine holdsN_loop (cursor := fun (cursor : FnLift × Usize) => NGoodLoose cursor.1) ?_
  rintro ⟨x0, x1⟩
  exact lift_select_fallback_loop.body s a bm mc s1 value entries idx x0 x1

theorem lift_select_fallback (self : FnLift) (input : LiftInput) (value : ssa.ValId)
    (entries : Slice beam.BeamArg) (idx : Usize) :
    HoldsN (FnLift.lift_select_fallback self input value entries idx)
      (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_select_fallback; narrow_effects

theorem lift_select (self : FnLift) (input : LiftInput) (idx : Usize) :
    HoldsN (FnLift.lift_select self input idx) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_select; narrow_effects

theorem lift_guard (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    HoldsN (FnLift.lift_guard self input a op idx) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_guard; narrow_effects

theorem read_map_keys_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (idx : Usize)
    (self : FnLift) (keys : alloc.vec.Vec ssa.ValId) (dsts : alloc.vec.Vec ssa.ValId) (k : Usize) :
    HoldsN (FnLift.read_map_keys_loop.body s a bm mc s1 entries idx self keys dsts k)
      (flowGoodN (fun cursor => NGoodLoose cursor.1) (fun out => NGoodLoose out.2.1)) (NGoodLoose self) := by
  unfold FnLift.read_map_keys_loop.body; narrow_effects

theorem read_map_keys_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize)
    (bm : beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg)
    (keys : alloc.vec.Vec ssa.ValId) (dsts : alloc.vec.Vec ssa.ValId) (idx : Usize) (k : Usize) :
    HoldsN (FnLift.read_map_keys_loop self s a bm mc s1 entries keys dsts idx k)
      (fun out => NGoodLoose out.2.1) (NGoodLoose self) := by
  unfold FnLift.read_map_keys_loop
  refine holdsN_loop (cursor := fun (cursor : FnLift × (alloc.vec.Vec ssa.ValId) × (alloc.vec.Vec
    ssa.ValId) × Usize) => NGoodLoose cursor.1) ?_
  rintro ⟨x0, x1, x2, x3⟩
  exact read_map_keys_loop.body s a bm mc s1 entries idx x0 x1 x2 x3

theorem read_map_keys (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (keys : alloc.vec.Vec ssa.ValId) (dsts : alloc.vec.Vec ssa.ValId) (idx : Usize) :
    HoldsN (FnLift.read_map_keys self input entries keys dsts idx)
      (fun out => NGoodLoose out.2.1) (NGoodLoose self) := by
  unfold FnLift.read_map_keys; narrow_effects

theorem write_element_dsts_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg)
    (dsts : Slice ssa.ValId) (idx : Usize) (self : FnLift) (k : Usize) :
    HoldsN (FnLift.write_element_dsts_loop.body s a bm mc s1 entries dsts idx self k)
      (flowGoodN (fun cursor => NGoodLoose cursor.1) (fun out => NGoodLoose out.2)) (NGoodLoose self) := by
  unfold FnLift.write_element_dsts_loop.body; narrow_effects

theorem write_element_dsts_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize)
    (bm : beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg)
    (dsts : Slice ssa.ValId) (idx : Usize) (k : Usize) :
    HoldsN (FnLift.write_element_dsts_loop self s a bm mc s1 entries dsts idx k)
      (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.write_element_dsts_loop
  refine holdsN_loop (cursor := fun (cursor : FnLift × Usize) => NGoodLoose cursor.1) ?_
  rintro ⟨x0, x1⟩
  exact write_element_dsts_loop.body s a bm mc s1 entries dsts idx x0 x1

theorem write_element_dsts (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (dsts : Slice ssa.ValId) (idx : Usize) :
    HoldsN (FnLift.write_element_dsts self input entries dsts idx)
      (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.write_element_dsts; narrow_effects

theorem lift_get_map_elements (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (idx : Usize) :
    HoldsN (FnLift.lift_get_map_elements self input a idx) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_get_map_elements; narrow_effects

theorem read_record_keys_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (idx : Usize)
    (self : FnLift) (keys : alloc.vec.Vec U32) (dsts : alloc.vec.Vec ssa.ValId) (k : Usize) :
    HoldsN (FnLift.read_record_keys_loop.body s a bm mc s1 entries idx self keys dsts k)
      (flowGoodN (fun cursor => NGoodLoose cursor.1) (fun out => NGoodLoose out.2.1)) (NGoodLoose self) := by
  unfold FnLift.read_record_keys_loop.body; narrow_effects

theorem read_record_keys_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize)
    (bm : beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg)
    (keys : alloc.vec.Vec U32) (dsts : alloc.vec.Vec ssa.ValId) (idx : Usize) (k : Usize) :
    HoldsN (FnLift.read_record_keys_loop self s a bm mc s1 entries keys dsts idx k)
      (fun out => NGoodLoose out.2.1) (NGoodLoose self) := by
  unfold FnLift.read_record_keys_loop
  refine holdsN_loop (cursor := fun (cursor : FnLift × (alloc.vec.Vec U32) × (alloc.vec.Vec ssa.ValId)
    × Usize) => NGoodLoose cursor.1) ?_
  rintro ⟨x0, x1, x2, x3⟩
  exact read_record_keys_loop.body s a bm mc s1 entries idx x0 x1 x2 x3

theorem read_record_keys (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (keys : alloc.vec.Vec U32) (dsts : alloc.vec.Vec ssa.ValId) (idx : Usize) :
    HoldsN (FnLift.read_record_keys self input entries keys dsts idx)
      (fun out => NGoodLoose out.2.1) (NGoodLoose self) := by
  unfold FnLift.read_record_keys; narrow_effects

theorem lift_get_record_elements (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (idx : Usize) :
    HoldsN (FnLift.lift_get_record_elements self input a idx) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_get_record_elements; narrow_effects

theorem read_record_fields_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (size : Option U32)
    (idx : Usize) (self : FnLift) (args : alloc.vec.Vec ssa.ValId) (keys : alloc.vec.Vec U32) (k : Usize) :
    HoldsN (FnLift.read_record_fields_loop.body s a bm mc s1 entries size idx self args keys k)
      (flowGoodN (fun cursor => NGoodLoose cursor.1) (fun out => NGoodLoose out.2.1)) (NGoodLoose self) := by
  unfold FnLift.read_record_fields_loop.body; narrow_effects

theorem read_record_fields_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize)
    (bm : beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg)
    (size : Option U32) (args : alloc.vec.Vec ssa.ValId) (idx : Usize) (keys : alloc.vec.Vec U32) (k : Usize) :
    HoldsN (FnLift.read_record_fields_loop self s a bm mc s1 entries size args idx keys k)
      (fun out => NGoodLoose out.2.1) (NGoodLoose self) := by
  unfold FnLift.read_record_fields_loop
  refine holdsN_loop (cursor := fun (cursor : FnLift × (alloc.vec.Vec ssa.ValId) × (alloc.vec.Vec U32)
    × Usize) => NGoodLoose cursor.1) ?_
  rintro ⟨x0, x1, x2, x3⟩
  exact read_record_fields_loop.body s a bm mc s1 entries size idx x0 x1 x2 x3

theorem read_record_fields (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (size : Option U32) (args : alloc.vec.Vec ssa.ValId) (idx : Usize) :
    HoldsN (FnLift.read_record_fields self input entries size args idx)
      (fun out => NGoodLoose out.2.1) (NGoodLoose self) := by
  unfold FnLift.read_record_fields; narrow_effects

theorem lift_put_record (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (idx : Usize) :
    HoldsN (FnLift.lift_put_record self input a idx) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_put_record; narrow_effects

theorem lift_update_record (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (idx : Usize) :
    HoldsN (FnLift.lift_update_record self input a idx) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_update_record; narrow_effects

theorem lift_map_or_record (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    HoldsN (FnLift.lift_map_or_record self input a op idx) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_map_or_record; narrow_effects

private theorem bif_arith_fst {s : FnLift} {input : LiftInput} {m f : U32}
    {res : FnLift × Option ssa.lift.ArithmeticOp}
    (h : (do
      let i1 ← input.extra.index_usize ssa.program.XA_ERLANG
      if m = i1 then do
        let s1 ← input.atoms.index_usize (UScalar.cast UScalarTy.Usize f)
        let «name» ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s1
        let b1 ← Str.Insts.CoreCmpPartialEqStr.eq «name» (toStr "+")
        if b1 = true then ok (s, some ssa.lift.ArithmeticOp.Add)
        else do
          let b2 ← Str.Insts.CoreCmpPartialEqStr.eq «name» (toStr "-")
          if b2 = true then ok (s, some ssa.lift.ArithmeticOp.Sub)
          else do
            let b3 ← Str.Insts.CoreCmpPartialEqStr.eq «name» (toStr "*")
            let o ← if b3 = true then ok (some ssa.lift.ArithmeticOp.Mul) else ok none
            ok (s, o)
      else ok (s, none)) = ok res) : res.1 = s := by
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · exact congrArg Prod.fst (Result.ok_injective h).symm
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · exact congrArg Prod.fst (Result.ok_injective h).symm
      · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        exact congrArg Prod.fst (Result.ok_injective h).symm
  · exact congrArg Prod.fst (Result.ok_injective h).symm

theorem lift_bif (self : FnLift) (input : LiftInput) (fail1 : beam.BeamArg) («bif» : beam.BeamArg)
    (args_a : Slice beam.BeamArg) (dst : beam.BeamArg) («at» : Usize) :
    HoldsN (FnLift.lift_bif self input fail1 «bif» args_a dst «at»)
      (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_bif
  narrow_effects
  all_goals (
    have hfst : _ = _ := bif_arith_fst (by assumption)
    dsimp only at hfst; subst hfst
    refine holdsN_mono (WorkerN.write _ _ _ _ _) (fun h => ?_)
    have hnr := MadeN.bif_instr_notRecv (by assumption)
    exact WorkerN.emit _ _ (MadeN.bif_instr (by assumption)) hnr.1 hnr.2 (MadeN.bif_instr_notFloat (by assumption)) h _ (by assumption))

theorem lift_runtime (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    HoldsN (FnLift.lift_runtime self input a op idx) (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  unfold FnLift.lift_runtime; narrow_effects

theorem lift_apply_or_make_fun (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (op : U16) (idx : Usize) :
    HoldsN (FnLift.lift_apply_or_make_fun self input a op idx)
      (fun out => NGoodLoose out.2) (NGoodLoose self) := by
  by_cases h171 : op = 171#u16
  · subst h171
    rintro okS ⟨res, after⟩ run
    unfold FnLift.lift_apply_or_make_fun at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨rc, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases rc with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact okS
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨rr, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have ok1 := WorkerN.read_list self input _ idx okS _ readRun
      obtain ⟨cf1, cf1Run, run⟩ := (bind_eq_ok _ _ _).mp run
      cases rr with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
        obtain rfl := Result.ok_injective cf1Run
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact ok1
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
        obtain rfl := Result.ok_injective cf1Run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        split at run
        · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact ok1
        · obtain ⟨⟨_, s2⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
          have ok2 := WorkerN.new_val s1 _ ok1 _ valRun
          obtain ⟨_, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
          simp only [ssa.lift.make_fun_instr] at siRun
          obtain rfl := Result.ok_injective siRun
          obtain ⟨s3, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
          have ok3 := WorkerN.emit s2 _ (by trivial) (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro _ _ h; cases h) ok2 _ emitRun
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨r2, s4⟩, writeRun, run⟩ := (bind_eq_ok _ _ _).mp run
          have ok4 := WorkerN.write s3 input _ _ idx ok3 _ writeRun
          obtain ⟨cf2, cf2Run, run⟩ := (bind_eq_ok _ _ _).mp run
          cases r2 with
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
            obtain rfl := Result.ok_injective cf2Run
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact ok4
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
            obtain rfl := Result.ok_injective cf2Run
            simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_ok] at run
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact ok4
  · unfold FnLift.lift_apply_or_make_fun; narrow_effects

end BeamcProofs.Top.NarrowRowsBase.WorkerN
