import BeamcProofs.CertCheck.ArithStep
import BeamcProofs.CertCheck.DirectFrom
import BeamcProofs.RouteB.E2.T14MakeFun

/-!
# No arithmetic barrier without an arithmetic call (PAIRED-ARITH)

`arith_from`: a step whose barrier is `B_ADD` or `B_SUB` is what a `CallRt BifAdd` / `BifSub` handed back. A `CallFunc` hands back `B_CALL_DIRECT` or `B_CALL_BIF` (`step_func_bar`), and a `CallRt` the
barrier of its own `RT_ENTRIES` row (`row_arith`: only `BifAdd` and `BifSub` have these two).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.SegprodBifCmp (bar_op_eq RowSym' one_op_callRt_row')
open BeamcProofs.CertCheck.BarrierRow (IsArith)

theorem direct_notArith : ¬ IsArith mach_verify.segprod.B_CALL_DIRECT := by
  unfold IsArith mach_verify.segprod.B_CALL_DIRECT mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB; decide
theorem bif_notArith : ¬ IsArith mach_verify.segprod.B_CALL_BIF := by
  unfold IsArith mach_verify.segprod.B_CALL_BIF mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB; decide
theorem callApply_notArith : ¬ IsArith mach_verify.segprod.B_CALL_APPLY := by
  unfold IsArith mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB; decide
theorem send_notArith : ¬ IsArith mach_verify.segprod.B_SEND := by
  unfold IsArith mach_verify.segprod.B_SEND mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB; decide
theorem bifcmp_notArith : ¬ IsArith mach_verify.segprod.B_BIFCMP := by
  unfold IsArith mach_verify.segprod.B_BIFCMP mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB; decide

set_option maxHeartbeats 2000000 in
/-- **Only `BifAdd` and `BifSub` have an arithmetic barrier in `RT_ENTRIES`.** -/
theorem row_arith {nt : BeamcCore.Mach.abi_names.native_thunk.NativeThunk}
    {r : BeamcCore.Verify.mach_verify.linear.table.RtEntry} (h : mach_verify.linear.table.rt_row nt = ok (some r))
    (hr : IsArith r.barrier) : nt = .BifAdd ∨ nt = .BifSub := by
  obtain ⟨a, ha, hmem, hkey⟩ := BeamcProofs.RouteB.E2.rt_row_sound h
  unfold mach_verify.linear.table.RT_ENTRIES at ha
  simp [BeamcProofs.RouteB.E2.ctx_exc, BeamcProofs.RouteB.E2.ctx_stack_limit, BeamcProofs.RouteB.E2.ctx_saved_sp,
    lift] at ha
  subst ha
  simp [Std.Array.make] at hmem
  unfold IsArith mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB at hr
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> first
    | exact .inl hkey.symm
    | exact .inr hkey.symm
    | (exfalso
       simp [mach_verify.linear.table.BAR_MAKE_FUN, mach_verify.linear.table.BAR_CALL_FUN,
         mach_verify.linear.table.BAR_PRIM, mach_verify.linear.table.BAR_CALL_APPLY,
         mach_verify.linear.table.BAR_MUL] at hr)

/-- A dynamic tail apply's barrier is no arithmetic one. -/
theorem tailApply_notArith : ¬ IsArith mach_verify.segprod.B_TAIL_APPLY := by
  unfold IsArith mach_verify.segprod.B_TAIL_APPLY mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB; decide

theorem direct_notAnyArith : ¬ BeamcProofs.CertCheck.ArithStep.IsAnyArith mach_verify.segprod.B_CALL_DIRECT := by
  unfold BeamcProofs.CertCheck.ArithStep.IsAnyArith IsArith mach_verify.segprod.B_CALL_DIRECT
    mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB mach_verify.segprod.B_MUL; decide
theorem bif_notAnyArith : ¬ BeamcProofs.CertCheck.ArithStep.IsAnyArith mach_verify.segprod.B_CALL_BIF := by
  unfold BeamcProofs.CertCheck.ArithStep.IsAnyArith IsArith mach_verify.segprod.B_CALL_BIF
    mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB mach_verify.segprod.B_MUL; decide
theorem send_notAnyArith : ¬ BeamcProofs.CertCheck.ArithStep.IsAnyArith mach_verify.segprod.B_SEND := by
  unfold BeamcProofs.CertCheck.ArithStep.IsAnyArith IsArith mach_verify.segprod.B_SEND
    mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB mach_verify.segprod.B_MUL; decide
theorem bifcmp_notAnyArith : ¬ BeamcProofs.CertCheck.ArithStep.IsAnyArith mach_verify.segprod.B_BIFCMP := by
  unfold BeamcProofs.CertCheck.ArithStep.IsAnyArith IsArith mach_verify.segprod.B_BIFCMP
    mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB mach_verify.segprod.B_MUL; decide
theorem tailApply_notAnyArith : ¬ BeamcProofs.CertCheck.ArithStep.IsAnyArith mach_verify.segprod.B_TAIL_APPLY := by
  unfold BeamcProofs.CertCheck.ArithStep.IsAnyArith IsArith mach_verify.segprod.B_TAIL_APPLY
    mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB mach_verify.segprod.B_MUL; decide

set_option maxHeartbeats 2000000 in
/-- **Only `BifAdd`, `BifSub` and `BifMul` have an arithmetic barrier in `RT_ENTRIES`.** -/
theorem row_arith_any {nt : BeamcCore.Mach.abi_names.native_thunk.NativeThunk}
    {r : BeamcCore.Verify.mach_verify.linear.table.RtEntry} (h : mach_verify.linear.table.rt_row nt = ok (some r))
    (hr : BeamcProofs.CertCheck.ArithStep.IsAnyArith r.barrier) : nt = .BifAdd ∨ nt = .BifSub ∨ nt = .BifMul := by
  obtain ⟨a, ha, hmem, hkey⟩ := BeamcProofs.RouteB.E2.rt_row_sound h
  unfold mach_verify.linear.table.RT_ENTRIES at ha
  simp [BeamcProofs.RouteB.E2.ctx_exc, BeamcProofs.RouteB.E2.ctx_stack_limit, BeamcProofs.RouteB.E2.ctx_saved_sp,
    lift] at ha
  subst ha
  simp [Std.Array.make] at hmem
  unfold BeamcProofs.CertCheck.ArithStep.IsAnyArith IsArith mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB
    mach_verify.segprod.B_MUL at hr
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> first
    | exact .inl hkey.symm
    | exact .inr (.inl hkey.symm)
    | exact .inr (.inr hkey.symm)
    | (exfalso
       simp [mach_verify.linear.table.BAR_MAKE_FUN, mach_verify.linear.table.BAR_CALL_FUN,
         mach_verify.linear.table.BAR_PRIM, mach_verify.linear.table.BAR_CALL_APPLY,
         mach_verify.linear.table.BAR_MUL] at hr)

section Step
variable {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
  {atoms : Slice String} {ar ar' : XA} {pos start : Usize} {sp sp' : I64} {on_path on' : alloc.vec.Vec U32}
  {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {b : U32} {imm : alloc.vec.Vec U64}
  {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : alloc.vec.Vec opt_verify.seg.Write}

/-- **A `CallFunc` hands back a direct call's or a builtin call's barrier.** -/
theorem step_func_bar {func k : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc func k) pos sp start on_path first prev sub =
      ok (.Ok (.Step (.Barrier b imm args roots) ws), p', ar', sp', on', first', prev', sub')) :
    b = mach_verify.segprod.B_CALL_DIRECT ∨ b = mach_verify.segprod.B_CALL_BIF ∨
      b = mach_verify.segprod.B_CALL_APPLY := by
  by_cases hd : func.val < 4294967040
  · obtain ⟨-, -, _, _, -, _, _, -, _, -, _, _, _, _, -, -, -, ho⟩ := BeamcProofs.RouteB.E2.one_op_callFunc hd h
    exact .inl (bar_op_eq ho)
  right
  by_cases hb : mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok func
  · obtain ⟨-, -, hc⟩ := BeamcProofs.RouteB.E2.one_op_callBifDirect hb h
    obtain ⟨_a1, _k, -, -, _m, _f, _n, -, -, _args, _ar1, -, -, _ws, _ar2, _roots, _imm, -, -, -,
      ho⟩ := BeamcProofs.RouteB.E2.call_bif_direct_ok hc
    exact .inl (bar_op_eq ho)
  by_cases hm : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok func
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hbr⟩ :=
      BeamcProofs.RouteB.E2.one_op_applyMfaPacked_barrier_or_export hm h
    rcases hbr with ⟨hb', -⟩ | ⟨hb', -⟩
    · exact .inl hb'
    · exact .inr hb'
  exfalso
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  obtain ⟨t1, ht1, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases e1 : func = t1
  · subst e1; exact hb ht1
  simp only [e1, ↓reduceIte] at h
  obtain ⟨t2, ht2, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases e2 : func = t2
  · subst e2; exact hm ht2
  simp only [e2, ↓reduceIte] at h
  split at h
  · simp at h
  · rename_i hge
    apply hge
    simp only [ge_iff_le, not_lt] at hd ⊢
    scalar_tac

private theorem bs_call_bar_op {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {s : Std.I64} {op b : Std.U32}
    {collects : Bool} {imm : alloc.vec.Vec Std.U64} {args : alloc.vec.Vec Std.U32}
    {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.bs_call p mf ar pos s op collects =
      ok (core.result.Result.Ok (mach_verify.segprod.Op.Step (.Barrier b imm args roots) ws), ar')) : b = op := by
  unfold mach_verify.segprod.bs_call at h
  have finish : ∀ {a0 : BeamcCore.Opt.ssa_sym.sym.Arena} {im0 : alloc.vec.Vec Std.U64}
      {ag0 : alloc.vec.Vec Std.U32},
      (do
        let cret ← lift (UScalar.cast .U32 p.ri.cret)
        let s1 ← lift (Array.to_slice (Array.make 1#usize [cret]))
        let (ws0, ar3) ← mach_verify.segprod.call_clobbers p a0 s1
        if collects = true then do
          let (r0, ar4) ← mach_verify.segprod.call_roots p mf ar3 pos s
          ok ((core.result.Result.Ok (mach_verify.segprod.Op.Step (.Barrier op im0 ag0 r0) ws0) :
            core.result.Result mach_verify.segprod.Op Std.U16), ar4)
        else
          ok ((core.result.Result.Ok (mach_verify.segprod.Op.Step (.Barrier op im0 ag0
            (alloc.vec.Vec.new opt_verify.seg.Loc)) ws0) :
            core.result.Result mach_verify.segprod.Op Std.U16), ar3)) =
        ok ((core.result.Result.Ok (mach_verify.segprod.Op.Step (.Barrier b imm args roots) ws) :
          core.result.Result mach_verify.segprod.Op Std.U16), ar') → b = op := by
    intro a0 im0 ag0 hf
    obtain ⟨_, -, hf⟩ := (bind_eq_ok _ _ _).mp hf
    obtain ⟨_, -, hf⟩ := (bind_eq_ok _ _ _).mp hf
    obtain ⟨⟨_, _⟩, -, hf⟩ := (bind_eq_ok _ _ _).mp hf
    split at hf
    · obtain ⟨⟨_, _⟩, -, hf⟩ := (bind_eq_ok _ _ _).mp hf
      have e := Result.ok_injective hf; simp only [Prod.mk.injEq] at e
      exact bar_op_eq (core.result.Result.Ok.inj e.1.symm)
    · have e := Result.ok_injective hf; simp only [Prod.mk.injEq] at e
      exact bar_op_eq (core.result.Result.Ok.inj e.1.symm)
  have body : ∀ {a1 : BeamcCore.Opt.ssa_sym.sym.Arena} {ms : Std.U32},
      (if collects = true then do
        let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) p.ri.args 2#usize
        let o ← mach_verify.segprod.const_before mf pos i1
        match o with
        | none => ok (core.result.Result.Err mach_verify.segprod.ERR_CALLRT, a1)
        | some c => do
          let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) p.ri.args 4#usize
          let o1 ← mach_verify.segprod.const_before mf pos i2
          match o1 with
          | none => ok (core.result.Result.Err mach_verify.segprod.ERR_CALLRT, a1)
          | some f => do
            let im ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U64) c
            let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) p.ri.args 3#usize
            let o2 ← mach_verify.segprod.const_before mf pos i3
            let (a2, im1, ag) ← match o2 with
              | none => do
                let (i4, a3) ← mach_verify.segprod.reg p a1 i3 s
                let ag1 ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U32) i4
                ok (a3, im, ag1)
              | some bits => do
                let im2 ← alloc.vec.Vec.push im bits
                ok (a1, im2, alloc.vec.Vec.new Std.U32)
            let im2 ← alloc.vec.Vec.push im1 f
            let ag1 ← alloc.vec.Vec.push ag ms
            let cret ← lift (UScalar.cast .U32 p.ri.cret)
            let s1 ← lift (Array.to_slice (Array.make 1#usize [cret]))
            let (ws0, ar3) ← mach_verify.segprod.call_clobbers p a2 s1
            if collects = true then do
              let (r0, ar4) ← mach_verify.segprod.call_roots p mf ar3 pos s
              ok ((core.result.Result.Ok (mach_verify.segprod.Op.Step (.Barrier op im2 ag1 r0) ws0) :
                core.result.Result mach_verify.segprod.Op Std.U16), ar4)
            else
              ok ((core.result.Result.Ok (mach_verify.segprod.Op.Step (.Barrier op im2 ag1
                (alloc.vec.Vec.new opt_verify.seg.Loc)) ws0) :
                core.result.Result mach_verify.segprod.Op Std.U16), ar3)
      else do
        let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) p.ri.args 2#usize
        let (i2, a2) ← mach_verify.segprod.reg p a1 i1 s
        let ag ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U32) i2
        let ag1 ← alloc.vec.Vec.push ag ms
        let cret ← lift (UScalar.cast .U32 p.ri.cret)
        let s1 ← lift (Array.to_slice (Array.make 1#usize [cret]))
        let (ws0, ar3) ← mach_verify.segprod.call_clobbers p a2 s1
        if collects = true then do
          let (r0, ar4) ← mach_verify.segprod.call_roots p mf ar3 pos s
          ok ((core.result.Result.Ok (mach_verify.segprod.Op.Step (.Barrier op (alloc.vec.Vec.new Std.U64) ag1 r0) ws0) :
            core.result.Result mach_verify.segprod.Op Std.U16), ar4)
        else
          ok ((core.result.Result.Ok (mach_verify.segprod.Op.Step (.Barrier op (alloc.vec.Vec.new Std.U64) ag1
            (alloc.vec.Vec.new opt_verify.seg.Loc)) ws0) :
            core.result.Result mach_verify.segprod.Op Std.U16), ar3)) =
        ok ((core.result.Result.Ok (mach_verify.segprod.Op.Step (.Barrier b imm args roots) ws) :
          core.result.Result mach_verify.segprod.Op Std.U16), ar') → b = op := by
    intro a1 ms hb0
    split at hb0
    · obtain ⟨_, -, hb0⟩ := (bind_eq_ok _ _ _).mp hb0
      obtain ⟨o, -, hb0⟩ := (bind_eq_ok _ _ _).mp hb0
      cases o with
      | none => have e := Result.ok_injective hb0; simp only [Prod.mk.injEq] at e; cases e.1
      | some c =>
        obtain ⟨_, -, hb0⟩ := (bind_eq_ok _ _ _).mp hb0
        obtain ⟨o1, -, hb0⟩ := (bind_eq_ok _ _ _).mp hb0
        cases o1 with
        | none => have e := Result.ok_injective hb0; simp only [Prod.mk.injEq] at e; cases e.1
        | some f =>
          obtain ⟨_, -, hb0⟩ := (bind_eq_ok _ _ _).mp hb0
          obtain ⟨_, -, hb0⟩ := (bind_eq_ok _ _ _).mp hb0
          obtain ⟨_, -, hb0⟩ := (bind_eq_ok _ _ _).mp hb0
          obtain ⟨⟨_, _, _⟩, -, hb0⟩ := (bind_eq_ok _ _ _).mp hb0
          obtain ⟨_, -, hb0⟩ := (bind_eq_ok _ _ _).mp hb0
          obtain ⟨_, -, hb0⟩ := (bind_eq_ok _ _ _).mp hb0
          obtain ⟨⟨_, _⟩, -, hb0⟩ := (bind_eq_ok _ _ _).mp hb0
          obtain ⟨⟨_, _⟩, -, hb0⟩ := (bind_eq_ok _ _ _).mp hb0
          obtain ⟨⟨_, _⟩, -, hb0⟩ := (bind_eq_ok _ _ _).mp hb0
          obtain ⟨⟨_, _⟩, -, hb0⟩ := (bind_eq_ok _ _ _).mp hb0
          have e := Result.ok_injective hb0; simp only [Prod.mk.injEq] at e
          exact bar_op_eq (core.result.Result.Ok.inj e.1.symm)
    · obtain ⟨_, -, hb0⟩ := (bind_eq_ok _ _ _).mp hb0
      obtain ⟨⟨_, _⟩, -, hb0⟩ := (bind_eq_ok _ _ _).mp hb0
      obtain ⟨_, -, hb0⟩ := (bind_eq_ok _ _ _).mp hb0
      obtain ⟨_, -, hb0⟩ := (bind_eq_ok _ _ _).mp hb0
      obtain ⟨_, -, hb0⟩ := (bind_eq_ok _ _ _).mp hb0
      obtain ⟨_, -, hb0⟩ := (bind_eq_ok _ _ _).mp hb0
      obtain ⟨⟨_, _⟩, -, hb0⟩ := (bind_eq_ok _ _ _).mp hb0
      have e := Result.ok_injective hb0; simp only [Prod.mk.injEq] at e
      exact bar_op_eq (core.result.Result.Ok.inj e.1.symm)
  split at h
  · split at h
    · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; cases e.1
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      exact body h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    exact body h

/-- **A runtime call that hands back an arithmetic barrier is `BifAdd` or `BifSub`.** -/
theorem step_rt_arith {sym : beamc_core.mach.RtSym} {k : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt sym k) pos sp start on_path first prev sub =
      ok (.Ok (.Step (.Barrier b imm args roots) ws), p', ar', sp', on', first', prev', sub')) (hb : IsArith b) :
    sym = .BifAdd ∨ sym = .BifSub := by
  by_cases hr : RowSym' sym
  · have hrc := one_op_callRt_row' hr h
    obtain ⟨nt, r, hnt, hrow, -, -, -, -, hres⟩ := BeamcProofs.RouteB.E2.rt_row_call_ok hrc
    have hbr : b = r.barrier := by
      rcases hres with ⟨_, _, -, -, ⟨-, -, -, _, _, -, -, -, _, _, -, _, _, _, _, -, -, -, ho⟩ |
        ⟨-, -, _, _, _, _, _, _, _, _, -, -, hp, -, -, -, -, -, hq⟩⟩ | ⟨-, -, ha⟩
      · exact bar_op_eq ho
      · obtain ⟨_, _, _, ho⟩ := BeamcProofs.RouteB.E2.prim_row_call_bar hp hq
        rw [bar_op_eq ho] at hb
        exact absurd hb (by unfold IsArith mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB; decide)
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, ho⟩ :=
          BeamcProofs.RouteB.E2.arith_call_ok ha
        exact bar_op_eq ho
    rw [hbr] at hb
    have hk := row_arith hrow hb
    unfold abi_names.native_thunk.NativeThunk.from_rt at hnt
    cases sym <;> simp only [Result.ok.injEq] at hnt <;> subst hnt <;> simp at hk ⊢
  exfalso
  cases sym <;> simp [RowSym', BeamcProofs.RouteB.E2.RowSym] at hr
  case Yield =>
    obtain ⟨_, _, -, -, -, hk, -⟩ := SegprodGcInline.one_op_callRtGc (sym := .Yield) trivial h
    cases hk
  case GcAlloc =>
    obtain ⟨_, _, -, -, -, hk, -⟩ := SegprodGcInline.one_op_callRtGc (sym := .GcAlloc) trivial h
    cases hk
  case Raise =>
    obtain ⟨ho, -⟩ := BeamcProofs.RouteB.E2.one_op_raise h
    cases ho
  case ApplyMfa =>
    obtain ⟨-, -, -, -, _, _, ho⟩ := one_op_applyMfa_step h
    exact callApply_notArith (bar_op_eq ho ▸ hb)
  case ApplyFun =>
    obtain ⟨-, -, -, -, _, _, ho⟩ := one_op_applyFun_step h
    exact absurd (bar_op_eq ho ▸ hb) (by
      unfold BeamcProofs.CertCheck.BarrierRow.IsArith mach_verify.segprod.B_CALL_FUN
        mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB
      decide)
  case BifCmp =>
    obtain ⟨-, -, _a3, _ex, _x, _y, _z, _a1, _a2, _ar1, _ar2, _ar3, _ws0, _ar4, _n, _i4, _ar5, _q, _ws1,
      _args, _v, -, -, -, -, -, -, -, -, _e, -, -, -, -, _h0, -, -, -, ho⟩ :=
      BeamcProofs.RouteB.E2.one_op_bifCmp h
    exact bifcmp_notArith (bar_op_eq ho ▸ hb)
  case Send =>
    obtain ⟨-, -, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, ho⟩ := BeamcProofs.RouteB.E2.one_op_send h
    exact send_notArith (bar_op_eq ho ▸ hb)
  case BsStartMatch =>
    unfold mach_verify.segprod.one_op at h
    obtain ⟨⟨_, _⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, -⟩ := e
    exact absurd (bs_call_bar_op h1 ▸ hb)
      (by unfold IsArith mach_verify.segprod.B_BS_START mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB; decide)
  case BsMatch =>
    unfold mach_verify.segprod.one_op at h
    obtain ⟨⟨_, _⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, -⟩ := e
    exact absurd (bs_call_bar_op h1 ▸ hb)
      (by unfold IsArith mach_verify.segprod.B_BS_MATCH mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB; decide)

/-- **A runtime call that hands back an arithmetic barrier (incl. `B_MUL`) is `BifAdd`, `BifSub` or `BifMul`.** -/
theorem step_rt_arith_any {sym : beamc_core.mach.RtSym} {k : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt sym k) pos sp start on_path first prev sub =
      ok (.Ok (.Step (.Barrier b imm args roots) ws), p', ar', sp', on', first', prev', sub'))
    (hb : BeamcProofs.CertCheck.ArithStep.IsAnyArith b) :
    sym = .BifAdd ∨ sym = .BifSub ∨ sym = .BifMul := by
  by_cases hr : RowSym' sym
  · have hrc := one_op_callRt_row' hr h
    obtain ⟨nt, r, hnt, hrow, -, -, -, -, hres⟩ := BeamcProofs.RouteB.E2.rt_row_call_ok hrc
    have hbr : b = r.barrier := by
      rcases hres with ⟨_, _, -, -, ⟨-, -, -, _, _, -, -, -, _, _, -, _, _, _, _, -, -, -, ho⟩ |
        ⟨-, -, _, _, _, _, _, _, _, _, -, -, hp, -, -, -, -, -, hq⟩⟩ | ⟨-, -, ha⟩
      · exact bar_op_eq ho
      · obtain ⟨_, _, _, ho⟩ := BeamcProofs.RouteB.E2.prim_row_call_bar hp hq
        rw [bar_op_eq ho] at hb
        exact absurd hb (by
          unfold BeamcProofs.CertCheck.ArithStep.IsAnyArith IsArith mach_verify.segprod.B_ADD
            mach_verify.segprod.B_SUB mach_verify.segprod.B_MUL; decide)
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, ho⟩ :=
          BeamcProofs.RouteB.E2.arith_call_ok ha
        exact bar_op_eq ho
    rw [hbr] at hb
    have hk := row_arith_any hrow hb
    unfold abi_names.native_thunk.NativeThunk.from_rt at hnt
    cases sym <;> simp only [Result.ok.injEq] at hnt <;> subst hnt <;> simp at hk ⊢
  exfalso
  cases sym <;> simp [RowSym', BeamcProofs.RouteB.E2.RowSym] at hr
  case Yield =>
    obtain ⟨_, _, -, -, -, hk, -⟩ := SegprodGcInline.one_op_callRtGc (sym := .Yield) trivial h
    cases hk
  case GcAlloc =>
    obtain ⟨_, _, -, -, -, hk, -⟩ := SegprodGcInline.one_op_callRtGc (sym := .GcAlloc) trivial h
    cases hk
  case Raise =>
    obtain ⟨ho, -⟩ := BeamcProofs.RouteB.E2.one_op_raise h
    cases ho
  case ApplyMfa =>
    obtain ⟨-, -, -, -, _, _, ho⟩ := one_op_applyMfa_step h
    exact absurd (bar_op_eq ho ▸ hb) (by
      unfold BeamcProofs.CertCheck.ArithStep.IsAnyArith IsArith mach_verify.segprod.B_CALL_APPLY
        mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB mach_verify.segprod.B_MUL
      decide)
  case ApplyFun =>
    obtain ⟨-, -, -, -, _, _, ho⟩ := one_op_applyFun_step h
    exact absurd (bar_op_eq ho ▸ hb) (by
      unfold BeamcProofs.CertCheck.ArithStep.IsAnyArith IsArith mach_verify.segprod.B_CALL_FUN
        mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB mach_verify.segprod.B_MUL
      decide)
  case BifCmp =>
    obtain ⟨-, -, _a3, _ex, _x, _y, _z, _a1, _a2, _ar1, _ar2, _ar3, _ws0, _ar4, _n, _i4, _ar5, _q, _ws1,
      _args, _v, -, -, -, -, -, -, -, -, _e, -, -, -, -, _h0, -, -, -, ho⟩ :=
      BeamcProofs.RouteB.E2.one_op_bifCmp h
    exact bifcmp_notAnyArith (bar_op_eq ho ▸ hb)
  case Send =>
    obtain ⟨-, -, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, ho⟩ := BeamcProofs.RouteB.E2.one_op_send h
    exact send_notAnyArith (bar_op_eq ho ▸ hb)
  case BsStartMatch =>
    unfold mach_verify.segprod.one_op at h
    obtain ⟨⟨_, _⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, -⟩ := e
    exact absurd (bs_call_bar_op h1 ▸ hb)
      (by unfold BeamcProofs.CertCheck.ArithStep.IsAnyArith IsArith mach_verify.segprod.B_BS_START
            mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB mach_verify.segprod.B_MUL; decide)
  case BsMatch =>
    unfold mach_verify.segprod.one_op at h
    obtain ⟨⟨_, _⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, -⟩ := e
    exact absurd (bs_call_bar_op h1 ▸ hb)
      (by unfold BeamcProofs.CertCheck.ArithStep.IsAnyArith IsArith mach_verify.segprod.B_BS_MATCH
            mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB mach_verify.segprod.B_MUL; decide)

end Step

variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
  {p0 : mach_verify.segprod.Prod} {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}

/-- **An arithmetic barrier is an arithmetic call's step** (`nc`: no `Jcc` pushes a barrier,
`EmptyArrive.jcc_notBarrier`). -/
theorem arith_from (I : Inv mf sigs atoms p0 steps ar C) {j : Nat} {a : SymStep} (ha : steps[j]? = some a)
    {b : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : a.kind = .Barrier b imm args roots)
    (nc : ∀ c : Call mf sigs atoms, C j = some c → ∀ cond l, c.op ≠ .Jcc cond l) (hb : IsArith b) :
    ∃ (c : Call mf sigs atoms) (s : beamc_core.mach.RtSym) (n : U32), C j = some c ∧ c.op = .CallRt s n ∧
      (s = .BifAdd ∨ s = .BifSub) ∧ ∃ ws, c.r = .Ok (.Step (.Barrier b imm args roots) ws) ∧
        Same (fresh (.Barrier b imm args roots) ws) a := by
  obtain ⟨c, hc, o, -⟩ := I.get j a ha
  have ops := bar_from I ha hk hc (nc c hc)
  have e := c.eq
  have ne : New BifOnly c.pB c.pA := by
    rcases ops with ⟨f, n, h⟩ | ⟨s, n, h⟩ <;> rw [h] at e
    · exact opBifOnly_CallFunc e
    · exact opBifOnly_CallRt e
  cases o with
  | @stepped kind ws hr hj same pre =>
    have s : skel kind = skel a.kind := same.1
    rw [hk] at s
    have h1 : kind = .Barrier b imm args roots := kind_of_skel s.symm fun _ _ _ h => by cases h
    subst h1
    rw [hr] at e
    rcases ops with ⟨f, n, h⟩ | ⟨s, n, h⟩ <;> rw [h] at e
    · rcases step_func_bar e with rfl | rfl | rfl
      · exact (direct_notArith hb).elim
      · exact (bif_notArith hb).elim
      · exact (callApply_notArith hb).elim
    · exact ⟨c, s, n, hc, h, step_rt_arith e hb, ws, hr, same⟩
  | @inCall lo b' hb' same pre =>
    have s := same.1
    rw [hk] at s
    have q := (ne.new j b' lo hb').2
    rw [s] at q
    rcases q with q | q | q
    · exact (bif_notArith (q ▸ hb)).elim
    · exact (tailApply_notArith (q ▸ hb)).elim
    · exact absurd (q ▸ hb) (by
        unfold BeamcProofs.CertCheck.BarrierRow.IsArith mach_verify.segprod.B_TAIL_FUN
          mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB
        decide)

/-- **An arithmetic barrier (incl. `B_MUL`) is an arithmetic call's step** (`nc`: no `Jcc` pushes a barrier,
`EmptyArrive.jcc_notBarrier`). -/
theorem arith_from_any (I : Inv mf sigs atoms p0 steps ar C) {j : Nat} {a : SymStep} (ha : steps[j]? = some a)
    {b : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : a.kind = .Barrier b imm args roots)
    (nc : ∀ c : Call mf sigs atoms, C j = some c → ∀ cond l, c.op ≠ .Jcc cond l)
    (hb : BeamcProofs.CertCheck.ArithStep.IsAnyArith b) :
    ∃ (c : Call mf sigs atoms) (s : beamc_core.mach.RtSym) (n : U32), C j = some c ∧ c.op = .CallRt s n ∧
      (s = .BifAdd ∨ s = .BifSub ∨ s = .BifMul) ∧ ∃ ws, c.r = .Ok (.Step (.Barrier b imm args roots) ws) ∧
        Same (fresh (.Barrier b imm args roots) ws) a := by
  obtain ⟨c, hc, o, -⟩ := I.get j a ha
  have ops := bar_from I ha hk hc (nc c hc)
  have e := c.eq
  have ne : New BifOnly c.pB c.pA := by
    rcases ops with ⟨f, n, h⟩ | ⟨s, n, h⟩ <;> rw [h] at e
    · exact opBifOnly_CallFunc e
    · exact opBifOnly_CallRt e
  cases o with
  | @stepped kind ws hr hj same pre =>
    have s : skel kind = skel a.kind := same.1
    rw [hk] at s
    have h1 : kind = .Barrier b imm args roots := kind_of_skel s.symm fun _ _ _ h => by cases h
    subst h1
    rw [hr] at e
    rcases ops with ⟨f, n, h⟩ | ⟨s, n, h⟩ <;> rw [h] at e
    · rcases step_func_bar e with rfl | rfl | rfl
      · exact (direct_notAnyArith hb).elim
      · exact (bif_notAnyArith hb).elim
      · exact absurd hb (by
          unfold BeamcProofs.CertCheck.ArithStep.IsAnyArith BeamcProofs.CertCheck.BarrierRow.IsArith
            mach_verify.segprod.B_CALL_APPLY mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB mach_verify.segprod.B_MUL
          decide)
    · exact ⟨c, s, n, hc, h, step_rt_arith_any e hb, ws, hr, same⟩
  | @inCall lo b' hb' same pre =>
    have s := same.1
    rw [hk] at s
    have q := (ne.new j b' lo hb').2
    rw [s] at q
    rcases q with q | q | q
    · exact (bif_notAnyArith (q ▸ hb)).elim
    · exact (tailApply_notAnyArith (q ▸ hb)).elim
    · exact absurd (q ▸ hb) (by
        unfold BeamcProofs.CertCheck.ArithStep.IsAnyArith IsArith mach_verify.segprod.B_TAIL_FUN
          mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB mach_verify.segprod.B_MUL
        decide)

end BeamcProofs.CertCheck.SegprodTrace
