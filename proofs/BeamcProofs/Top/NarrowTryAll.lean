import BeamcProofs.Top.NarrowTryBitstring
import BeamcProofs.Top.NarrowRowsAll

/-!
# `GoodELen` across the remaining `lift_instr` callees (`NarrowTryAll`)

Closes `apply_hstack`, `lift_stack`, `raise_error`, `raise_tagged`, `lift_exception`,
`lift_update_record`, and `lift_map_or_record` on top of the green `NarrowTry*` stack.
-/

namespace BeamcProofs.Top.NarrowTryAll

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftHandlerOrigin (Pushed PushedRow RowsOk apply_stack_rows)
open BeamcProofs.Top.NarrowRawTryEdges (GoodE)
open BeamcProofs.Top.NarrowTryBase
open BeamcProofs.Top.NarrowTryWorkers

/-- Every `push` recorded in `s.effs` satisfies `PushedRow m`. -/
def EffsPushed (m : beam.BeamModule) (s : FnLift) : Prop :=
  ∀ (idx : Usize) (e : ssa.lift.Eff) (p : U32 × U32 × Bool),
    ssa.lift.FnLift.eff s idx = ok e → e.push = some p → PushedRow m p.2

private theorem eff_clone_push {e e1 : ssa.lift.Eff}
    (h : ssa.lift.Eff.Insts.CoreCloneClone.clone e = ok e1) :
    e1.push = e.push := by
  unfold ssa.lift.Eff.Insts.CoreCloneClone.clone at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h
  cases hp : e.push <;> simp_all [core.option.Option.Insts.CoreCloneClone.clone, BuiltinClone]

private theorem close_res_ok {P : Prop} {α E : Type}
    {r : core.result.Result Never E} {u : α}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame E) r = ok (.Ok u)) : P := by
  cases r with
  | Ok x => exact nomatch x
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h

theorem apply_hstack_goodELen (self : FnLift) (input : LiftInput) (idx : Usize)
    (heffs : EffsPushed input.m self) :
    HoldsG (FnLift.apply_hstack self input idx)
      (fun out => GoodELen input.m self out.2) True := by
  intro ⟨res, after⟩ _ run
  unfold FnLift.apply_hstack at run
  obtain ⟨e, he, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e1, hcl, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨st, hst, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [BeamcProofs.Sim.BeamToSsa.LiftHandlerOrigin.clone_rows] at hst
  obtain rfl := Result.ok_injective hst
  obtain ⟨⟨b, st1⟩, happ, run⟩ := (bind_eq_ok _ _ _).mp run
  cases hb : b with
  | true =>
    simp only [hb, ite_true] at run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    refine ⟨le_refl _, fun _ ⟨hp, hc, hs⟩ => ⟨hp, hc, ?_⟩⟩
    exact apply_stack_rows happ hs
      (fun p hpush => heffs idx e p he ((eff_clone_push hcl).symm.trans hpush))
  | false =>
    simp only [hb, Bool.false_eq_true, ite_false] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact goodELen_refl _ _

theorem raise_error_goodELen (self : FnLift) (input : LiftInput) (reason : ssa.ValId)
    (atIdx : Usize) (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins) :
    HoldsG (FnLift.raise_error self input reason atIdx)
      (fun out => ∀ u, out.1 = .Ok u → GoodELen input.m self out.2) True := by
  intro out _ run u hu
  unfold FnLift.raise_error at run
  obtain ⟨⟨r, s1⟩, he, run⟩ := (bind_eq_ok _ _ _).mp run
  have h1 := WorkerE.exc_edge (m := input.m) self input atIdx rfl code (r, s1) trivial he
  obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    obtain rfl := Result.ok_injective hcf
    obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    dsimp only at hu; rw [hu] at hr1
    exact close_res_ok hr1
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    obtain rfl := Result.ok_injective hcf
    have g1 := h1 val rfl
    cases val with
    | none =>
      simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at run
      obtain ⟨⟨b', o'⟩, hfr, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      have hd : s1.blocks.deref = s1.blocks.slice := by
        rw [Slice.eq_iff, alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val]
      have g2 := FinishE.finish_raise (m := input.m) s1 _ _ (b', o') (hd ▸ hfr)
      exact goodELen_trans g1 g2
    | some e =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨s2, hp0, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨s3, ht, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      have g2 := WorkerE.prim0_non_try (m := input.m) s1 _ _ _ (by intro h; cases h) s2 trivial hp0
      have g3 := WorkerE.terminate (m := input.m) s2 _ s3 trivial ht
      exact goodELen_trans (goodELen_trans g1 g2) g3

theorem raise_tagged_goodELen (self : FnLift) (input : LiftInput) (tag_atom : U32)
    (a : beam.BeamArg) (atIdx : Usize) (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins) :
    HoldsG (FnLift.raise_tagged self input tag_atom a atIdx)
      (fun out => ∀ u, out.1 = .Ok u → GoodELen input.m self out.2) True := by
  intro out _ run u hu
  unfold FnLift.raise_tagged at run
  obtain ⟨⟨r, s1⟩, hread, run⟩ := (bind_eq_ok _ _ _).mp run
  have h1 := WorkerE.read (m := input.m) self input a atIdx rfl (r, s1) trivial hread
  obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    obtain rfl := Result.ok_injective hcf
    obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    dsimp only at hu
    rw [hu] at hr1
    exact close_res_ok hr1
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    obtain rfl := Result.ok_injective hcf
    obtain ⟨⟨t, s2⟩, hca, run⟩ := (bind_eq_ok _ _ _).mp run
    have h2 := WorkerE.const_atom_g (m := input.m) s1 tag_atom (t, s2) trivial hca
    obtain ⟨⟨d, s3⟩, hnv, run⟩ := (bind_eq_ok _ _ _).mp run
    have h3 := WorkerE.new_val (m := input.m) s2 ssa.ValType.Term (d, s3) trivial hnv
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨s4, hem, run⟩ := (bind_eq_ok _ _ _).mp run
    have h4 := WorkerE.emit_non_try (m := input.m) s3 _ (by simp [NarrowHandlerEdge.IsTryEdgeInstr])
      s4 trivial hem
    have h5 := raise_error_goodELen s4 input d atIdx code out trivial run u hu
    exact goodELen_trans (goodELen_trans (goodELen_trans (goodELen_trans h1 h2) h3) h4) h5

theorem lift_exception_goodELen (self : FnLift) (input : LiftInput)
    (a : Slice beam.BeamArg) (op : U16) (idx : Usize)
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (heffs : EffsPushed input.m self) :
    HoldsG (FnLift.lift_exception self input a op idx)
      (fun out => ∀ u, out.1 = .Ok u → GoodELen input.m self out.2) True := by
  have clear_and_apply :
      HoldsG (do
        let ba ← Slice.index_usize a 0#usize
        let o ← ssa.lift.FnLift.rid self ba
        let self1 ← match o with
          | none => ok self
          | some r => do
            let i ← lift (UScalar.cast .Usize r)
            let (_, back) ← alloc.vec.Vec.index_mut
              (core.slice.index.SliceIndexUsizeSlice (Option ssa.ValId)) self.regs i
            ok { self with regs := back none }
        let (r, self2) ← ssa.lift.FnLift.apply_hstack self1 input idx
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok (), self2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame beamc_core.CompileError) residual
          ok (r1, self2))
        (fun out => ∀ u, out.1 = .Ok u → GoodELen input.m self out.2) True := by
    intro out _ run u hu
    obtain ⟨ba, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨s1, hs1, run⟩ := (bind_eq_ok _ _ _).mp run
    have ⟨h1, heffs1⟩ : GoodELen input.m self s1 ∧ EffsPushed input.m s1 := by
      cases o with
      | none => obtain rfl := Result.ok_injective hs1; exact ⟨goodELen_refl _ _, heffs⟩
      | some r =>
        obtain ⟨_, _, hs1⟩ := (bind_eq_ok _ _ _).mp hs1
        obtain ⟨⟨_, _⟩, _, hs1⟩ := (bind_eq_ok _ _ _).mp hs1
        obtain rfl := Result.ok_injective hs1
        exact ⟨goodELen_of_fields rfl rfl rfl rfl, heffs⟩
    obtain ⟨⟨r, s2⟩, happ, run⟩ := (bind_eq_ok _ _ _).mp run
    have h2 := apply_hstack_goodELen s1 input idx heffs1 (r, s2) trivial happ
    obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      dsimp only at hu; rw [hu] at hr1; exact close_res_ok hr1
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      obtain rfl := Result.ok_injective run
      exact goodELen_trans h1 h2
  have do_raise_tagged : ∀ tag : U32,
      HoldsG (do
        let ba ← Slice.index_usize a 0#usize
        let (r, self1) ← ssa.lift.FnLift.raise_tagged self input tag ba idx
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok (), self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame beamc_core.CompileError) residual
          ok (r1, self1))
        (fun out => ∀ u, out.1 = .Ok u → GoodELen input.m self out.2) True := by
    intro tag out _ run u hu
    obtain ⟨ba, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, s1⟩, hrt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      dsimp only at hu; rw [hu] at hr1; exact close_res_ok hr1
    | Ok u0 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      obtain rfl := Result.ok_injective run
      exact raise_tagged_goodELen self input tag ba idx code (.Ok u0, s1) trivial hrt u0 rfl
  unfold FnLift.lift_exception
  split
  · exact clear_and_apply
  · exact clear_and_apply
  · exact clear_and_apply
  · exact clear_and_apply
  · -- op 106 (GetException)
    intro out _ run u hu
    obtain ⟨ba, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨s1, hs1, run⟩ := (bind_eq_ok _ _ _).mp run
    have ⟨h1, heffs1⟩ : GoodELen input.m self s1 ∧ EffsPushed input.m s1 := by
      cases o with
      | none => obtain rfl := Result.ok_injective hs1; exact ⟨goodELen_refl _ _, heffs⟩
      | some r =>
        obtain ⟨_, _, hs1⟩ := (bind_eq_ok _ _ _).mp hs1
        obtain ⟨⟨_, _⟩, _, hs1⟩ := (bind_eq_ok _ _ _).mp hs1
        obtain rfl := Result.ok_injective hs1
        exact ⟨goodELen_of_fields rfl rfl rfl rfl, heffs⟩
    obtain ⟨⟨r, s2⟩, happ, run⟩ := (bind_eq_ok _ _ _).mp run
    have h2 := apply_hstack_goodELen s1 input idx heffs1 (r, s2) trivial happ
    obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      dsimp only at hu; rw [hu] at hr1; exact close_res_ok hr1
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      obtain ⟨⟨c, s3⟩, hnv1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨rsn, s4⟩, hnv2, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨st, s5⟩, hnv3, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨si, hsi, run⟩ := (bind_eq_ok _ _ _).mp run
      have hsi_not_try : ¬ NarrowHandlerEdge.IsTryEdgeInstr si := by
        unfold ssa.lift.get_exception_instr at hsi
        obtain ⟨_, _, hsi⟩ := (bind_eq_ok _ _ _).mp hsi
        obtain ⟨_, _, hsi⟩ := (bind_eq_ok _ _ _).mp hsi
        obtain ⟨_, _, hsi⟩ := (bind_eq_ok _ _ _).mp hsi
        obtain rfl := Result.ok_injective hsi
        simp [NarrowHandlerEdge.IsTryEdgeInstr]
      obtain ⟨s6, hem, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨s7, hclob, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      exact goodELen_trans (goodELen_trans h1 h2)
        (goodELen_trans
          (goodELen_trans (WorkerE.new_val s2 _ (c, s3) trivial hnv1)
            (WorkerE.new_val s3 _ (rsn, s4) trivial hnv2))
          (goodELen_trans
            (WorkerE.new_val s4 _ (st, s5) trivial hnv3)
            (goodELen_trans
              (WorkerE.emit_non_try s5 _ hsi_not_try s6 trivial hem)
              (goodELen_trans (WorkerE.clobber_x s6 s7 trivial hclob)
                (goodELen_of_fields rfl rfl rfl rfl)))))
  · intro out _ run u hu
    obtain ⟨tag, _, run⟩ := (bind_eq_ok _ _ _).mp run
    exact do_raise_tagged tag out trivial run u hu
  · exact do_raise_tagged _
  · exact do_raise_tagged _
  · exact do_raise_tagged _
  · -- op 73
    intro out _ run u hu
    obtain ⟨⟨r, s1⟩, hca, run⟩ := (bind_eq_ok _ _ _).mp run
    have h1 := WorkerE.const_atom_g (m := input.m) self _ (r, s1) trivial hca
    obtain ⟨⟨r1, s2⟩, hre, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r1 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      obtain ⟨r2, hr2, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      dsimp only at hu; rw [hu] at hr2; exact close_res_ok hr2
    | Ok u0 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      obtain rfl := Result.ok_injective run
      exact goodELen_trans h1 (raise_error_goodELen s1 input r idx code (.Ok u0, s2) trivial hre u0 rfl)
  · exact holdsG_fail

private theorem map_put_not_try {dst : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {fail1 : Option ssa.BlockId} {exact : Bool} {ins : ssa.SsaInstr}
    (h : ssa.lift.map_put_instr dst args fail1 exact = ok ins) :
    ¬ NarrowHandlerEdge.IsTryEdgeInstr ins := by
  unfold ssa.lift.map_put_instr ssa.lift.result_primitive at h
  obtain ⟨op, hop, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h
  cases exact <;> simp at hop <;> subst hop <;> simp [NarrowHandlerEdge.IsTryEdgeInstr]

private theorem record_update_not_try {dst : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {size : U32} {idxs : alloc.vec.Vec U32} {inplace : Bool} {ins : ssa.SsaInstr}
    (h : ssa.lift.record_update_instr dst args size idxs inplace = ok ins) :
    ¬ NarrowHandlerEdge.IsTryEdgeInstr ins := by
  unfold ssa.lift.record_update_instr ssa.lift.result_primitive at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h
  simp [NarrowHandlerEdge.IsTryEdgeInstr]

private theorem lift_stack_tail {self s2 : FnLift} {input : LiftInput}
    {regs : alloc.vec.Vec (Option ssa.ValId)} {idx : Usize}
    {r : core.result.Result Unit beamc_core.CompileError}
    (heffs : EffsPushed input.m self)
    (h : FnLift.apply_hstack { self with regs := regs } input idx = ok (r, s2)) :
    GoodELen input.m self s2 :=
  goodELen_trans (goodELen_of_fields rfl rfl rfl rfl)
    (apply_hstack_goodELen { self with regs := regs } input idx heffs (r, s2) trivial h)

theorem lift_stack_goodELen (self : FnLift) (input : LiftInput)
    (a : Slice beam.BeamArg) (op : U16) (idx : Usize)
    (heffs : EffsPushed input.m self) :
    HoldsG (FnLift.lift_stack self input a op idx)
      (fun out => ∀ u, out.1 = .Ok u → GoodELen input.m self out.2) True := by
  unfold FnLift.lift_stack
  try_effects
  all_goals first
    | exact goodELen_refl _ _
    | try_close_goodE
    | try_residual_ok_absurd
    | (dsimp only; exact lift_stack_tail heffs (by assumption))

private theorem lift_map_put_tail {self s1 s2 s3 s4 s5 s6 : FnLift} {input : LiftInput}
    {rba : beam.BeamArg} {ridx : Usize} {rr : core.result.Result ssa.ValId beamc_core.CompileError}
    {l : Slice beam.BeamArg} {idx : Usize}
    {rl : core.result.Result (alloc.vec.Vec ssa.ValId) beamc_core.CompileError}
    {re : core.result.Result (Option ssa.BlockId) beamc_core.CompileError} {e : Option ssa.BlockId}
    {dst : ssa.ValId} {args : alloc.vec.Vec ssa.ValId} {fail1 : Option ssa.BlockId} {exact : Bool}
    {ins : ssa.SsaInstr}
    (hg : GoodE input.m self) (afits : s6.blocks.val.length < 2 ^ 32)
    (h1 : FnLift.read self input rba ridx = ok (rr, s1))
    (h2 : FnLift.read_list s1 input l idx = ok (rl, s2))
    (h3 : ∀ x, re = .Ok x → GoodELen input.m s2 s3)
    (hbr : core.result.Result.Insts.CoreOpsTry.branch re = ok (core.ops.control_flow.ControlFlow.Continue e))
    (h4 : FnLift.new_val s3 ssa.ValType.Term = ok (dst, s4))
    (h5 : ssa.lift.map_put_instr dst args fail1 exact = ok ins)
    (h6 : FnLift.emit s4 ins = ok s5)
    (h7 : GoodELen input.m s5 s6) :
    GoodE input.m s6 ∧ self.blocks.val.length ≤ s6.blocks.val.length := by
  have ⟨hg1, hlen1⟩ := NarrowTryCallSites.read_goodE self input rba ridx hg (rr, s1) h1
  have ⟨hg2, hlen2⟩ := NarrowTryOtherSites.read_list_goodE s1 input l idx rfl hg1 (rl, s2) h2
  have g3 := h3 e (by
    cases re with
    | Ok x =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hbr
      exact congrArg core.result.Result.Ok (core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective hbr))
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hbr)
  have g4 := WorkerE.new_val (m := input.m) s3 ssa.ValType.Term (dst, s4) trivial h4
  have g5 := WorkerE.emit_non_try (m := input.m) s4 ins (map_put_not_try h5) s5 trivial h6
  have hg3 := g3.2 (Nat.lt_of_le_of_lt (Nat.le_trans g4.1 (Nat.le_trans g5.1 h7.1)) afits) hg2
  have hg4 := g4.2 (Nat.lt_of_le_of_lt (Nat.le_trans g5.1 h7.1) afits) hg3
  have hg5 := g5.2 (Nat.lt_of_le_of_lt h7.1 afits) hg4
  exact ⟨h7.2 afits hg5,
    Nat.le_trans (le_of_eq (hlen2.trans hlen1).symm)
      (Nat.le_trans g3.1 (Nat.le_trans g4.1 (Nat.le_trans g5.1 h7.1)))⟩

theorem lift_update_record_goodE' (self : FnLift) (input : LiftInput)
    (a : Slice beam.BeamArg) (idx : Usize)
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (fits : self.blocks.val.length < 2 ^ 32) (hg : GoodE input.m self)
    (after : FnLift) (run : FnLift.lift_update_record self input a idx = ok (.Ok (), after)) :
    GoodE input.m after :=
  NarrowTryRecordBifSites.lift_update_record_goodE code fits hg run

private theorem branch_continue_eq_ok {α E : Type} {r : core.result.Result α E} {v : α}
    (hb : core.result.Result.Insts.CoreOpsTry.branch r =
      ok (core.ops.control_flow.ControlFlow.Continue v)) : r = .Ok v := by
  cases r with
  | Ok x =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hb
    exact congrArg core.result.Result.Ok
      (core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective hb))
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hb

theorem lift_map_or_record_goodE' (self : FnLift) (input : LiftInput)
    (a : Slice beam.BeamArg) (op : U16) (idx : Usize)
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (fits : self.blocks.val.length < 2 ^ 32) (hg : GoodE input.m self)
    (after : FnLift) (afits : after.blocks.val.length < 2 ^ 32)
    (run : FnLift.lift_map_or_record self input a op idx = ok (.Ok (), after)) :
    GoodE input.m after := by
  have do_map_put :
      ∀ (op0 : U16) (s0 : FnLift),
        (do
          let mu ← alloc.boxed.Box.new_uninit (Array ssa.ValId 1#usize)
          let ba ← Slice.index_usize a 1#usize
          let (r, self1) ← ssa.lift.FnLift.read s0 input ba idx
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let x ← alloc.boxed.BoxMaybeUninit.write alloc.alloc.Global mu
              (Array.make 1#usize [ val ] : Array ssa.ValId 1#usize)
            let y ← lift (Std.Array.to_slice x)
            let ret := alloc.slice.Slice.into_vec y
            let ba1 ← Slice.index_usize a 4#usize
            let s ← ssa.lift.list_of ba1
            let (r1, self2) ← ssa.lift.FnLift.read_list self1 input s idx
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let s1 := alloc.vec.Vec.deref val1
              let ret1 ← alloc.vec.Vec.extend_from_slice ssa.ValId.Insts.CoreCloneClone ret s1
              let ba2 ← Slice.index_usize a 0#usize
              let (r2, self3) ← ssa.lift.FnLift.fail_edge self2 input ba2 idx
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                let (d, self4) ← ssa.lift.FnLift.new_val self3 ssa.ValType.Term
                let si ← ssa.lift.map_put_instr d ret1 val2 (op0 = beam.opcodes.OP_PUT_MAP_EXACT)
                let self5 ← ssa.lift.FnLift.emit self4 si
                let ba3 ← Slice.index_usize a 2#usize
                let (r3, self6) ← ssa.lift.FnLift.write self5 input ba3 d idx
                let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                match cf3 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  ok (core.result.Result.Ok (), self6)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r4 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Unit (core.convert.FromSame beamc_core.CompileError) residual
                  ok (r4, self6)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame beamc_core.CompileError) residual
                ok (r3, self3)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame beamc_core.CompileError) residual
              ok (r2, self2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame beamc_core.CompileError) residual
            ok (r1, self1)) = ok (.Ok (), after) →
        GoodE input.m s0 → GoodE input.m after := by
    intro op0 s0 h hgs0
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨ba, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨r, s1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
    cases cf with
    | Break res =>
      obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective h)
      exact close_res_ok (heq ▸ hr1)
    | Continue val =>
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      simp only [lift, bind_ok] at h
      obtain ⟨ba1, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨s, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨r1, s2⟩, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
      cases cf1 with
      | Break res =>
        obtain ⟨r2, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective h)
        exact close_res_ok (heq ▸ hr2)
      | Continue val1 =>
        obtain ⟨ret1, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨ba2, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨r2, s3⟩, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
        cases cf2 with
        | Break res =>
          obtain ⟨r3, hr3, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective h)
          exact close_res_ok (heq ▸ hr3)
        | Continue val2 =>
          obtain ⟨⟨d, s4⟩, hd, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨si, hsi, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨s5, hem, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨ba3, _, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨r3, s6⟩, hr3, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨cf3, hcf3, h⟩ := (bind_eq_ok _ _ _).mp h
          cases cf3 with
          | Break res =>
            obtain ⟨r4, hr4, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective h)
            exact close_res_ok (heq ▸ hr4)
          | Continue _ =>
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact (lift_map_put_tail hgs0 afits hr hr1
              (WorkerE.fail_edge (m := input.m) s2 input ba2 idx rfl code (r2, s3) trivial hr2)
              hcf2 hd hsi hem
              (WorkerE.write (m := input.m) s5 input ba3 d idx rfl (r3, s6) trivial hr3)).1
  unfold FnLift.lift_map_or_record at run
  split at run
  · exact do_map_put _ self run hg
  · exact do_map_put _ self run hg
  · -- op 158: lift_get_map_elements
    obtain ⟨⟨r, s1⟩, hcall, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
    cases cf with
    | Break res =>
      obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
      exact close_res_ok (heq ▸ hr1)
    | Continue _ =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact (NarrowTryBitstring.lift_get_map_elements self input a idx (r, s1) trivial hcall).2 afits hg
  · -- op 188: lift_get_record_elements
    obtain ⟨⟨r, s1⟩, hcall, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
    cases cf with
    | Break res =>
      obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
      exact close_res_ok (heq ▸ hr1)
    | Continue _ =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact (NarrowTryBitstring.lift_get_record_elements self input a idx (r, s1) trivial hcall).2 afits hg
  · -- op 189: lift_put_record
    obtain ⟨⟨r, s1⟩, hcall, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
    cases cf with
    | Break res =>
      obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
      exact close_res_ok (heq ▸ hr1)
    | Continue u =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact (NarrowTryBitstring.lift_put_record self input a idx code (r, s1) hg hcall u
        (branch_continue_eq_ok hcf)).2 afits hg
  · -- op 181: lift_update_record
    obtain ⟨⟨r, s1⟩, hcall, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
    cases cf with
    | Break res =>
      obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
      exact close_res_ok (heq ▸ hr1)
    | Continue _ =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      rw [branch_continue_eq_ok hcf] at hcall
      exact NarrowTryRecordBifSites.lift_update_record_goodE code fits hg hcall
  · -- op 191: GetRecordField
    obtain ⟨ba, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, s1⟩, hr, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
    cases cf with
    | Break res =>
      obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
      exact close_res_ok (heq ▸ hr1)
    | Continue val =>
      obtain ⟨ba1, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨r1, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨cf1, hcf1, run⟩ := (bind_eq_ok _ _ _).mp run
      cases cf1 with
      | Break res =>
        obtain ⟨r2, hr2, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
        exact close_res_ok (heq ▸ hr2)
      | Continue val1 =>
        obtain ⟨ba2, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨r2, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨cf2, hcf2, run⟩ := (bind_eq_ok _ _ _).mp run
        cases cf2 with
        | Break res =>
          obtain ⟨r3, hr3, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
          exact close_res_ok (heq ▸ hr3)
        | Continue val2 =>
          obtain ⟨ba3, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨r3, s2⟩, hr3, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨cf3, hcf3, run⟩ := (bind_eq_ok _ _ _).mp run
          cases cf3 with
          | Break res =>
            obtain ⟨r4, hr4, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
            exact close_res_ok (heq ▸ hr4)
          | Continue val3 =>
            simp only [lift, bind_ok] at run
            obtain ⟨⟨d, s3⟩, hp1, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨ba4, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨⟨r4, s4⟩, hw, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨cf4, hcf4, run⟩ := (bind_eq_ok _ _ _).mp run
            cases cf4 with
            | Break res =>
              obtain ⟨r5, hr5, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨heq, _⟩ := Prod.mk.inj (Result.ok_injective run)
              exact close_res_ok (heq ▸ hr5)
            | Continue _ =>
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
              have g1 := WorkerE.read (m := input.m) self input ba idx rfl (r, s1) trivial hr
              have g2 := WorkerE.fail_edge (m := input.m) s1 input ba3 idx rfl code (r3, s2) trivial hr3 val3
                (branch_continue_eq_ok hcf3)
              have g3 := WorkerE.prim1_non_try (m := input.m) s2 (ssa.PrimOp.GetRecordField val1 val2)
                _ _ _ (by intro h; cases h) (d, s3) trivial hp1
              have g4 := WorkerE.write (m := input.m) s3 input ba4 d idx rfl (r4, s4) trivial hw
              exact (goodELen_trans g1 (goodELen_trans g2 (goodELen_trans g3 g4))).2 afits hg
  · -- wildcard
    simp at run

end BeamcProofs.Top.NarrowTryAll
