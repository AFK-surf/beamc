import BeamcProofs.CertCheck.HopEff
import BeamcProofs.CertCheck.SegprodGcStub
import BeamcProofs.CertCheck.SegprodGcDispatch
import BeamcProofs.CertCheck.JccSteps

/-! # A collection's `Float` clobbers and does nothing (EFF-ENV-FIXED (c), SEGPROD, P4)

A runtime collection point (`GrowStack`, `CallRt Yield | GcAlloc`, a cold stub's `Jcc`) pushes a
`Float` before its `Gc`: `push_rt_clobbers`, one write of `NONE` ("unknown") per register the runtime
may change, and the flags (`Clob`). The walk takes it as an empty step of the same call (`StaySel`): the
machine has not moved, and a clobber's write says nothing of the machine, so the step's effect holds
with the reads unchanged (`eff_clob`). With `HopEff.eff_data` / `eff_frame` and a tail resolver's
`FrameExit` (TAIL-COH) these are the `Float` steps the producer pushes. -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.ClobEff

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.E2 (branch_cases residual_err)
open BeamcProofs.CertCheck.SubstMemo (vec_push_ok)
open BeamcProofs.CertCheck.SegprodTrace (Call Ext)

/-- A clobber: "unknown" written to a register or the flags. -/
def Clob (w : opt_verify.seg.Write) : Prop :=
  w.val = opt_verify.seg.NONE ∧ ((∃ r, w.loc = .Reg r) ∨ w.loc = .Flags)

/-! ### What `push_rt_clobbers` writes -/

theorem clob_push {ws ws' : alloc.vec.Vec opt_verify.seg.Write} {w : opt_verify.seg.Write}
    (h : alloc.vec.Vec.push ws w = ok ws') (hw : Clob w) (hs : ∀ x ∈ ws.val, Clob x) :
    ∀ x ∈ ws'.val, Clob x := by
  rw [vec_push_ok h]
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hs x hx
  · rw [List.mem_singleton.mp hx]; exact hw

theorem clob_unless {r : U32} {ws ws' : alloc.vec.Vec opt_verify.seg.Write} {b : Bool}
    (h : (if b = true then ok ws else alloc.vec.Vec.push ws
      ({ loc := (opt_verify.seg.Loc.Reg r), val := opt_verify.seg.NONE } : opt_verify.seg.Write)) =
      ok ws') (hs : ∀ x ∈ ws.val, Clob x) : ∀ x ∈ ws'.val, Clob x := by
  by_cases hk : b = true
  · rw [if_pos hk] at h
    cases Result.ok_injective h
    exact hs
  · rw [if_neg hk] at h
    exact clob_push h ⟨rfl, .inl ⟨r, rfl⟩⟩ hs

theorem clob_loop0 {p : mach_verify.segprod.Prod} {keep : Slice U32}
    {ws : alloc.vec.Vec opt_verify.seg.Write}
    {y : alloc.vec.Vec U8 × U8 × U8 × U8 × U8 × U8 × U8 × alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.push_caller_saved_none_loop0 p ws keep 0#usize = ok y)
    (hs : ∀ x ∈ ws.val, Clob x) : ∀ x ∈ y.2.2.2.2.2.2.2.val, Clob x := by
  unfold mach_verify.segprod.push_caller_saved_none_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec opt_verify.seg.Write × Usize) =>
      mach_verify.segprod.push_caller_saved_none_loop0.body p keep x.1 x.2)
    (fun x => ∀ w ∈ x.1.val, Clob w)
    (fun y => ∀ w ∈ y.2.2.2.2.2.2.2.val, Clob w)
    ?_ ?_ (ws, 0#usize) y hs h
  · intro x x' hx hb
    unfold mach_verify.segprod.push_caller_saved_none_loop0.body at hb
    dsimp only at hb
    split at hb
    · obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨r, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨b, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨ws1, hws1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq] at e
      subst e
      by_cases hbc : b = true
      · rw [if_pos hbc] at hws1
        cases Result.ok_injective hws1
        exact hx
      · rw [if_neg hbc] at hws1
        obtain ⟨b1, -, hws1⟩ := (bind_eq_ok _ _ _).mp hws1
        exact clob_unless hws1 hx
    · cases Result.ok_injective hb
  · intro x y hx hb
    unfold mach_verify.segprod.push_caller_saved_none_loop0.body at hb
    dsimp only at hb
    split at hb
    · obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact hx

theorem clob_loop1 {v : alloc.vec.Vec U8} {keep : Slice U32}
    {ws y : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.push_caller_saved_none_loop1 v ws keep 0#usize = ok y)
    (hs : ∀ x ∈ ws.val, Clob x) : ∀ x ∈ y.val, Clob x := by
  unfold mach_verify.segprod.push_caller_saved_none_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec opt_verify.seg.Write × Usize) =>
      mach_verify.segprod.push_caller_saved_none_loop1.body v keep x.1 x.2)
    (fun x => ∀ w ∈ x.1.val, Clob w) (fun y => ∀ w ∈ y.val, Clob w)
    ?_ ?_ (ws, 0#usize) y hs h
  · intro x x' hx hb
    unfold mach_verify.segprod.push_caller_saved_none_loop1.body at hb
    dsimp only at hb
    split at hb
    · obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨r, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨b, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨ws1, hws1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq] at e
      subst e
      exact clob_unless hws1 hx
    · cases Result.ok_injective hb
  · intro x y hx hb
    unfold mach_verify.segprod.push_caller_saved_none_loop1.body at hb
    dsimp only at hb
    split at hb
    · obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact hx

set_option maxHeartbeats 1000000 in
/-- `push_caller_saved_none` with the pinned registers kept (a collection's `Gc` rebinds `heap` /
`reds` itself) pushes clobbers only. -/
theorem clob_none {p : mach_verify.segprod.Prod} {ws ws' : alloc.vec.Vec opt_verify.seg.Write}
    {keep : Slice U32} (h : mach_verify.segprod.push_caller_saved_none p ws keep true = ok ws')
    (hs : ∀ x ∈ ws.val, Clob x) : ∀ x ∈ ws'.val, Clob x := by
  unfold mach_verify.segprod.push_caller_saved_none at h
  obtain ⟨y, hy, h⟩ := (bind_eq_ok _ _ _).mp h
  have h1 := clob_loop0 hy hs
  obtain ⟨v, i, i1, i2, i3, i4, i5, ws1⟩ := y
  simp only [SegprodTrace.uncurry_eq] at h
  try dsimp only at h h1
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws2, hws2, h⟩ := (bind_eq_ok _ _ _).mp h
  have h2 := clob_unless hws2 h1
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws3, hws3, h⟩ := (bind_eq_ok _ _ _).mp h
  have h3 := clob_unless hws3 h2
  obtain ⟨ws4, hws4, h⟩ := (bind_eq_ok _ _ _).mp h
  have h4 := clob_loop1 hws4 h3
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws5, hws5, h⟩ := (bind_eq_ok _ _ _).mp h
  have h5 := clob_unless hws5 h4
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws6, hws6, h⟩ := (bind_eq_ok _ _ _).mp h
  have h6 := clob_unless hws6 h5
  simp only [↓reduceIte] at h
  cases Result.ok_injective h
  exact h6

/-- The first step a call pushed, at the old length of the steps, writes clobbers only. -/
def ClobAt (p p' : mach_verify.segprod.Prod) : Prop :=
  ∃ st, p'.steps.val[p.steps.val.length]? = some st ∧ ∀ w ∈ st.writes.val, Clob w

theorem ClobAt.ext {p p1 p' : mach_verify.segprod.Prod} (a : ClobAt p p1) (e : Ext p1 p') :
    ClobAt p p' := by
  obtain ⟨st, h, c⟩ := a
  obtain ⟨st', h', s⟩ := e.mono.get _ _ h
  exact ⟨st', h', by rw [← s.2.1]; exact c⟩

/-- **`push_rt_clobbers`** appends a step of clobbers. -/
theorem clobAt_rt {p p1 : mach_verify.segprod.Prod} {first prev first1 prev1 : U32}
    {keep : Slice U32}
    (h : mach_verify.segprod.push_rt_clobbers p first prev keep = ok (.Ok (), p1, first1, prev1)) :
    ClobAt p p1 := by
  unfold mach_verify.segprod.push_rt_clobbers at h
  obtain ⟨ws, hws, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨w, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws1, hws1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, p0⟩, hps, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  have hc : ∀ x ∈ ws1.val, Clob x := by
    refine clob_push hws1 ?_ (clob_none hws (fun x hx => absurd hx (by simp)))
    unfold mach_verify.segprod.flags_none at hw
    cases Result.ok_injective hw
    exact ⟨rfl, .inr rfl⟩
  rcases branch_cases hcf with ⟨v, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · dsimp only at h
    obtain ⟨⟨p2, f2⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, -, -⟩ := e
    obtain ⟨hst, -, -, -⟩ := BeamcProofs.RouteB.E2.push_step_ok hps
    have a0 : ClobAt p p0 := ⟨⟨.Float, ws1, opt_verify.seg.NONE, opt_verify.seg.NONE, opt_verify.seg.NONE⟩,
      by rw [hst]; simp, hc⟩
    exact a0.ext (SegprodTrace.link_ext hl)
  · dsimp only at h
    obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr
    simp at h

/-- The stub arm of `jcc` from `push_rt_clobbers` on (`SegprodGcStub.stub_tail_gc`'s text): the
clobbers are its first step, and the rest only appends. -/
theorem clob_tail {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {pos : Std.Usize} {stub : mach_verify.segprod.Stub} {first prev : Std.U32}
    {s1 : Slice Std.U32} {roots kept : alloc.vec.Vec opt_verify.seg.Loc}
    {ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {s : Std.I64}
    {sub : alloc.vec.Vec mach_verify.segprod.Task} {o p' ar' first' prev' sub'}
    (h : (do
            let (r, p1, first1, prev1) ←
              mach_verify.segprod.push_rt_clobbers p first prev s1
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let room ← mach_verify.segprod.heap_room p1 mf pos stub
              let (r1, p2) ←
                mach_verify.segprod.push_step p1 (opt_verify.seg.StepKind.Gc
                  stub.sp roots kept room)
                  (alloc.vec.Vec.new opt_verify.seg.Write)
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                let (p3, first2) ←
                  mach_verify.segprod.link p2 first1 prev1 val
                let c ← mach_verify.segprod.cut_of p3 stub.back
                if c != opt_verify.seg.NONE
                then
                  let (r2, p4) ← mach_verify.segprod.push_edge p3 mf c s
                  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                  match cf2 with
                  | core.ops.control_flow.ControlFlow.Continue val1 =>
                    let (p5, first3) ←
                      mach_verify.segprod.link p4 first2 val val1
                    ok (core.result.Result.Ok mach_verify.segprod.Op.Done, p5,
                      ar1, first3, val, sub)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r3 ←
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        mach_verify.segprod.Op (core.convert.FromSame Std.U16)
                        residual
                    ok (r3, p4, ar1, first2, val, sub)
                else
                  let «at» ← mach_verify.segprod.label_at p3 stub.back
                  if «at» = mach_verify.segprod.NOPOS
                  then
                    ok (core.result.Result.Err
                      mach_verify.segprod.ERR_MISSING_LABEL, p3, ar1, first2,
                      val, sub)
                  else
                    ok (core.result.Result.Ok (mach_verify.segprod.Op.Goto
                      «at»), p3, ar1, first2, val, sub)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    mach_verify.segprod.Op (core.convert.FromSame Std.U16)
                    residual
                ok (r2, p2, ar1, first1, prev1, sub)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  mach_verify.segprod.Op (core.convert.FromSame Std.U16)
                  residual
              ok (r1, p1, ar1, first1, prev1, sub)) =
        ok (.Ok o, p', ar', first', prev', sub')) :
    ClobAt p p' := by
  obtain ⟨⟨r, p1, f1, q1⟩, hpr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨v, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · cases v
    refine (clobAt_rt hpr).ext ?_
    dsimp only at h
    obtain ⟨room, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨r1, p2⟩, hps, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases branch_cases hcf1 with ⟨g, rfl, rfl⟩ | ⟨c1, rfl, rfl⟩
    · dsimp only at h
      obtain ⟨⟨p3, f3⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
      have e3 : Ext p1 p3 := (SegprodTrace.push_step_ext hps).trans (SegprodTrace.link_ext hl)
      obtain ⟨c, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨⟨r2, p4⟩, hpe, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
        rcases branch_cases hcf2 with ⟨e, rfl, rfl⟩ | ⟨c2, rfl, rfl⟩
        · dsimp only at h
          obtain ⟨⟨p5, f5⟩, hl2, h⟩ := (bind_eq_ok _ _ _).mp h
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, rfl, -⟩ := e
          exact (e3.trans (SegprodTrace.push_edge_ext hpe)).trans (SegprodTrace.link_ext hl2)
        · dsimp only at h
          obtain ⟨r3, hr, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨c', rfl⟩ := residual_err hr
          simp at h
      · obtain ⟨a, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · simp at h
        · have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, rfl, -⟩ := e
          exact e3
    · dsimp only at h
      obtain ⟨r2, hr, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨c', rfl⟩ := residual_err hr
      simp at h
  · dsimp only at h
    obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr
    simp at h

/-- **A cold stub's `Jcc`** pushes its clobbers first. -/
theorem jcc_stub_clob {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {s : Std.I64}
    {cond : beamc_core.mach.Cond} {label : Std.U32} {on_path : alloc.vec.Vec Std.U32}
    {first prev : Std.U32} {sub : alloc.vec.Vec mach_verify.segprod.Task}
    {stub : mach_verify.segprod.Stub} {o p' ar' first' prev' sub'}
    (hst : mach_verify.segprod.stub_at p mf label = ok (some stub))
    (h : mach_verify.segprod.jcc p mf ar pos s cond label on_path first prev sub =
      ok (.Ok o, p', ar', first', prev', sub')) :
    ClobAt p p' := by
  unfold mach_verify.segprod.jcc at h
  obtain ⟨o0, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hst] at ho
  cases Result.ok_injective ho
  dsimp only at h
  -- Each branch is the `gc_roots NONE` shape or the `jcc_loop0 ; gc_roots ; jcc_loop1 (save-slot
  -- addresses) ; jcc_loop2` shape (or their copies 3 / 4 / 5), or the `stub_reg_split ; roots` shape
  -- (T6b-1), behind `stub_slots_ok` and `falls_to`.
  split at h
  · split at h
    · simp at h
    · obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      split at h
      · simp at h
      · obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
          split at h
          · (try split at h) <;> first
              | (obtain ⟨⟨roots, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                 obtain ⟨keep, -, h⟩ := (bind_eq_ok _ _ _).mp h
                 exact clob_tail h)
              | (obtain ⟨rs, -, h⟩ := (bind_eq_ok _ _ _).mp h
                 obtain ⟨⟨more, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                 obtain ⟨⟨ar2, addrs⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                 obtain ⟨roots, -, h⟩ := (bind_eq_ok _ _ _).mp h
                 obtain ⟨keep, -, h⟩ := (bind_eq_ok _ _ _).mp h
                 exact clob_tail h)
              | (obtain ⟨⟨rr, kept⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                 obtain ⟨⟨roots, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                 obtain ⟨keep, -, h⟩ := (bind_eq_ok _ _ _).mp h
                 exact clob_tail h)
          · simp at h
        · simp at h
  · obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · (try split at h) <;> first
          | (obtain ⟨⟨roots, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
             obtain ⟨keep, -, h⟩ := (bind_eq_ok _ _ _).mp h
             exact clob_tail h)
          | (obtain ⟨rs, -, h⟩ := (bind_eq_ok _ _ _).mp h
             obtain ⟨⟨more, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
             obtain ⟨⟨ar2, addrs⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
             obtain ⟨roots, -, h⟩ := (bind_eq_ok _ _ _).mp h
             obtain ⟨keep, -, h⟩ := (bind_eq_ok _ _ _).mp h
             exact clob_tail h)
          | (obtain ⟨⟨rr, kept⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
             obtain ⟨⟨roots, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
             obtain ⟨keep, -, h⟩ := (bind_eq_ok _ _ _).mp h
             exact clob_tail h)
      · simp at h
    · simp at h

/-! ### The step's effect -/

/-- The calls that push a collection's clobbers: an inline collection point (`GcOp`) and a `Jcc` to a
cold stub. -/
def GcCall {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) : Prop :=
  (SegprodGcDispatch.GcOp c.op ∧ ∃ kind ws, c.r = .Ok (.Step kind ws)) ∨
    ∃ cond l sb o, c.op = .Jcc cond l ∧ mach_verify.segprod.stub_at c.pB mf l = ok (some sb) ∧
      c.r = .Ok o

/-- **A collection call's first step is its clobbers.** -/
theorem clobAt_call {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) (g : GcCall c) : ClobAt c.pB c.pA := by
  obtain ⟨pB, arB, op, pos, sp, start, onPath, first, prev, sub, r, pA, arA, sp', onPath', first',
    prev', sub', atOp, eq⟩ := c
  rcases g with ⟨g, kind, ws, hr⟩ | ⟨cond, l, sb, o, ho, hs, hr⟩
  · dsimp only at g hr ⊢
    subst hr
    cases op with
    | GrowStack frame =>
      obtain ⟨_, _, -, hc, -⟩ := SegprodGcInline.one_op_growStack eq
      exact clobAt_rt hc
    | CallRt sym safepoint =>
      obtain ⟨_, _, -, hc, -⟩ := SegprodGcInline.one_op_callRtGc g eq
      exact clobAt_rt hc
    | _ => exact (g : False).elim
  · dsimp only at ho hs hr ⊢
    subst ho hr
    unfold mach_verify.segprod.one_op at eq
    simp only at eq
    obtain ⟨⟨r1, p1, ar1, f1, v1, s1⟩, hy, h1⟩ := (bind_eq_ok _ _ _).mp eq
    have e := Result.ok_injective h1
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact jcc_stub_clob hs hy

/-- **Clobbers say nothing of the machine**: they are the effect of no move. -/
theorem stepEffect_clob {A : WArena} {E : WEnv} {R : Reads} {ws : List opt_verify.seg.Write}
    (h : ∀ w ∈ ws, Clob w) : StepEffect A E R R ws := by
  have none : ∀ l i, ¬ LastWrite ws l i := by
    rintro l i ⟨k, hk, -, hv, hi, -⟩
    apply hi
    rw [← hv, (h _ (List.getElem_mem hk)).1]
    exact SegprodSound.seg_none_val
  have mem : memW ws = [] := by
    unfold memW
    rw [List.filterMap_eq_nil_iff]
    intro w hw
    rcases (h w hw).2 with ⟨r, e⟩ | e <;> rw [e]
  exact
    { regW := fun r i l => absurd l (none _ i)
      regK := fun _ _ => rfl
      flagsW := fun i l => absurd l (none _ i)
      flagsK := fun _ => rfl
      mem := fun _ _ => ⟨[], by rw [mem]; rfl, fun k hk => absurd hk (by rw [mem]; simp),
        by rw [mem]; rfl⟩ }

/-- A collection call is no tail resolver call, so at its steps the walk reads the machine as it is. -/
theorem seen_gc {World : Type} {X : CutWalk.CutCtx World} {W : CutWalk.SegCalls} {ci : Usize}
    {σ : BeamcProofs.Sim.MachEv.State World} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {c : Call W.mf W.sigs W.atoms} (hc : W.C ci y.2.2.1.step.val = some c) (g : GcCall c) :
    CutWalk.seen X W ci σ y = σ :=
  if_neg fun ⟨c', h', ht, _⟩ => by
    rw [hc] at h'
    cases h'
    obtain ⟨hr, _, _, _, _, -, ho, -⟩ := ht
    rcases g with ⟨g, _⟩ | ⟨_, _, _, _, hj, -⟩
    · rw [ho] at g
      exact (g : False)
    · rw [ho] at hj
      cases hj

/-- **`eff` at a collection's `Float`** (`HopMach.eff`, EFF-ENV-FIXED (c)): the empty step of a
collection call at its first step (`StaySel`: the walk stays in the call, the machine does not move)
has the clobbers as its effect, in every environment. -/
theorem eff_clob {World : Type} {X : CutWalk.CutCtx World} {W : CutWalk.SegCalls} {ci : Usize}
    {σ : BeamcProofs.Sim.MachEv.State World} {steps : List opt_verify.seg.SymStep}
    {y y' : BeamcProofs.RouteB.Checker.Walk.WState} {stp : opt_verify.seg.SymStep}
    {c : Call W.mf W.sigs W.atoms}
    (I : SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci))
    (hstp : steps[y.2.2.1.step.val]? = some stp) (hc : W.C ci y.2.2.1.step.val = some c)
    (g : GcCall c) (hj : y.2.2.1.step.val = c.pB.steps.val.length)
    (st : CutWalk.StaySel W ci y y') (A : WArena) (E : WEnv) :
    StepEffect A E (Reads.ofState (CutWalk.seen X W ci σ y).m)
      (Reads.ofState (CutWalk.seen X W ci σ y').m) (alloc.vec.Vec.deref stp.writes).val := by
  rw [seen_gc hc g, seen_gc (st c hc) g, BeamcProofs.Ssa.deref_val]
  refine stepEffect_clob ?_
  obtain ⟨b, hb, cl⟩ := clobAt_call c g
  obtain ⟨c1, hc1, o, -⟩ := I.get _ _ hstp
  rw [hc] at hc1
  cases hc1
  cases o with
  | stepped _ hl _ _ =>
    exfalso
    have := (List.getElem?_eq_some_iff.mp hb).1
    omega
  | inCall _ hb1 same _ =>
    rw [hj, hb] at hb1
    cases hb1
    rw [← same.2.1]
    exact cl

end BeamcProofs.CertCheck.ClobEff
