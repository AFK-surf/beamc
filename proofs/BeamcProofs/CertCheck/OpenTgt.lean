import BeamcProofs.CertCheck.OpenSide
import BeamcProofs.CertCheck.SegprodLand
import BeamcProofs.CertCheck.SegprodEnter
import BeamcProofs.RouteB.E2.Framed

/-!
# The machine's half of OPEN-SIDE (SEGPROD, P4)

What `OpenPrem` asks of the machine where an event opens an epoch (a paired barrier, a `Gc` event):

* `run_ctxAddr`: no `MachEv` step moves the process's `ctx` address (a runtime row keeps it, every other
  edge keeps the process), so it is kept over a runtime call, a collection and a callee's whole run.
* `event_next`: the walk restarts at the event step's `next`.
* `tgtPc_back`: `TgtPc` at the restart when the machine is back from the call (`BackAtPc`): in the same
  function, SP and `ctx` kept, at a point from which the next step's call is reached over absorbed ops.
  `back_row` gives `BackAtPc` for a runtime row that resumes at the next op, `back_call` for any `CallBack`,
  `back_callee` for a compiled callee's run by its contract (`CalleeOk`, a named premise). `back_follows` gives
  the absorbed run from the producer's link (`event_follows`); `framed_of_roots` that a call's frame is
  entered, or its function saves nothing (`segprod.rs` `call_roots`: a call without a safepoint too).
* `tgtPc_backEdge`: back from a cold stub whose `back` is a cut, the walk still at the `Jcc`'s cut edge
  (`EdgeAt`, EDGE-AT-PC).
* `tgtPc_tailBarrier`: after a tail resolver's `Barrier` the machine is at its `FrameExit` (`TailAt`).

An event whose step is an empty one (a further step of the call the machine is at) is `tgtPc_stay`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.OpenTgt

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutEndLabel
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CallMove (restart)
open BeamcProofs.CertCheck.SegprodTrace (Call Absorb Follows)
open BeamcProofs.RouteB.Checker.CallContract (CallBack)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.Sim (MachEvStep)
open BeamcProofs.Sim.MachEv (Arch Abi Prog AbiTable AbiRow RowSat)
open BeamcProofs.Spec (Trace Runtime)

/-! ## The `ctx` address -/

/-- **No machine step moves the process's `ctx` address.** -/
theorem step_ctxAddr {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {s s' : BeamcProofs.Sim.MachEv.State W} {tr : Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s') : s'.proc.ctxAddr = s.proc.ctxAddr := by
  cases h with
  | rtCall _ _ _ hrow =>
    unfold RowSat at hrow
    obtain ⟨-, -, -, -, -, -, -, -, ca, -⟩ := hrow
    exact ca
  | _ => rfl

/-- **`OpenPrem.ctxAddr`**: over any stretch of the trajectory. -/
theorem run_ctxAddr {World : Type} {X : CutCtx World} {mabi : Abi} (T : MTrace X mabi) (k : Nat) :
    ∀ n, (∀ j, k ≤ j → j < k + n → ∀ L, T.len = some L → j < L) →
      (T.st (k + n)).proc.ctxAddr = (T.st k).proc.ctxAddr
  | 0, _ => rfl
  | n + 1, h => (step_ctxAddr (T.step (k + n) fun L hL => h (k + n) (by omega) (by omega) L hL)).trans
      (run_ctxAddr T k n fun j a b => h j a (by omega))

/-! ## Where the walk restarts -/

set_option maxHeartbeats 3000000 in
/-- **A `Gc` event leaves the cursor at its step's `next`.** -/
theorem gc_event_next {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {y : WState}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st' : certcheck_mach.MState} {cur' : certcheck_mach.Cursor} {k}
    (h : Iter s choices y (ar', st', cur', .Gc k, false)) :
    ∃ stp, s.steps.val[y.2.2.1.step.val]? = some stp ∧ cur'.step = stp.next := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running h
  obtain ⟨ar, st, cur, ev, run⟩ := y
  simp only at hr
  subst hr
  unfold Iter at h
  simp only at h ⊢
  have no : ∀ {z : WState} {G : Prop},
      (ok (cont z) : Result (ControlFlow WState (certcheck_mach.Ev × BeamcCore.Opt.ssa_sym.sym.Arena ×
        certcheck_mach.MState × certcheck_mach.Cursor))) = ok (cont (ar', st', cur', .Gc k, false)) →
      (z.2.2.2.1 ≠ .Gc k ∨ z.2.2.2.2 = true) → G := by
    intro z G e hz
    cases Result.ok_injective e
    rcases hz with hz | hz
    · exact absurd rfl hz
    · cases hz
  have yes : ∀ {z : WState} {n : Std.U32},
      (ok (cont z) : Result (ControlFlow WState (certcheck_mach.Ev × BeamcCore.Opt.ssa_sym.sym.Arena ×
        certcheck_mach.MState × certcheck_mach.Cursor))) = ok (cont (ar', st', cur', .Gc k, false)) →
      z.2.2.1.step = n → cur'.step = n := by
    intro z n e hz
    cases Result.ok_injective e
    exact hz
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte] at h
  split at h
  · exact no h (.inl (by simp))
  peel_bind h as i with hi
  split at h
  · exact no h (.inl (by simp))
  peel_bind h as i2 with hi2
  peel_bind h as stp with hstp
  have hs := step_at hi2 hstp
  refine ⟨stp, hs, ?_⟩
  split at h
  · -- `Float`
    split at h
    · peel_bind h
      split at h
      · exact no h (.inl (by simp))
      peel_bind h
      peel_bind h
      split at h
      · exact no h (.inl (by simp))
      peel_bind h
      peel_bind h
      peel_bind h
      peel_bind h as ⟨p, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h
      · exact no h (.inl (by simp))
      split at h
      · exact no h (.inl (by simp))
      peel_bind h as ⟨b, ar2, st2⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h
      · exact no h (.inl (by simp))
      · exact no h (.inl (by simp))
    · peel_bind h as ⟨b, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h
      · exact no h (.inr rfl)
      · exact no h (.inl (by simp))
  · -- `Stutter`
    peel_bind h as ⟨b, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · exact no h (.inr rfl)
    · exact no h (.inl (by simp))
  · -- `Barrier`: a `B_BIFCMP` step's `Gc` event
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · peel_bind h as ⟨a, ar0, st0⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      peel_bind h
      split at h
      · exact no h (.inl (by simp))
      -- CMP-OPERANDS: both operands are terms
      peel_bind h
      split at h
      swap
      · exact no h (.inl (by simp))
      peel_bind h as ⟨b, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h
      · peel_bind h
        peel_bind h
        exact yes h rfl
      · exact no h (.inl (by simp))
    · peel_bind h as ⟨a, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      peel_bind h
      split at h
      · exact no h (.inl (by simp))
      peel_bind h
      split at h
      · exact no h (.inl (by simp))
      peel_bind h
      exact no h (.inl (by simp))
  · -- `Gc`
    peel_bind h as ⟨b, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · exact yes h rfl
    · exact no h (.inl (by simp))
  · -- `Branch`
    peel_bind h
    split at h
    · exact no h (.inl (by simp))
    peel_bind h
    peel_bind h
    split at h
    · exact no h (.inl (by simp))
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h as ⟨c, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · exact no h (.inl (by simp))
    peel_bind h as ⟨ar2, st2⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h <;> exact no h (.inl (by simp))
  · -- `Join`
    peel_bind h as ⟨b, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · exact no h (.inr rfl)
    · exact no h (.inl (by simp))
  · -- `End`
    peel_bind h as o
    split at h
    · exact no h (.inl (by simp))
    peel_bind h as ⟨o1, ar1, st1⟩
    change (match o1 with | none => _ | some r => _) = _ at h
    split at h
    · exact no h (.inl (by simp))
    peel_bind h
    split at h <;> exact no h (.inl (by simp))

/-- **The walk restarts at the event step's `next`**, after a paired barrier or a `Gc` event the target side
accepts. -/
theorem event_next {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {y : WState}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} {psT ps' : certcheck_mach.path_check.P}
    (hi : Iter s choices y (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (hev : (∃ step op imm args, ev = .Barrier step op imm args) ∨ ∃ k, ev = .Gc k) :
    ∃ stp, s.steps.val[y.2.2.1.step.val]? = some stp ∧ (restart ar2 st2 cur2).2.2.1.step = stp.next := by
  obtain ⟨hb, hk⟩ := tgtEvent_cur hte
  rcases hev with ⟨step, op, imm, args, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨stp, hs, rfl⟩ := hb _ _ _ _ rfl
    have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
    obtain ⟨ar0, st0, cur0, ev0, run⟩ := y
    simp only at hr
    subst hr
    unfold Iter at hi
    obtain ⟨rfl, -, -⟩ := body_barrier hi rfl
    exact ⟨stp, hs, rfl⟩
  · obtain rfl := hk (fun _ _ _ _ e => by cases e)
    exact gc_event_next hi

/-- **The restart's call follows the event step's**, and a call entered from another is entered at its first
step. -/
theorem event_follows {W : SegCalls} {ci : Std.Usize} {s : opt_verify.seg.Segment} {y y' : WState}
    (I : SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (nx : ∃ stp, s.steps.val[y.2.2.1.step.val]? = some stp ∧ y'.2.2.1.step = stp.next)
    (hnx : y'.2.2.1.step ≠ opt_verify.seg.NONE) {c : Call W.mf W.sigs W.atoms}
    (hc : W.C ci y.2.2.1.step.val = some c) :
    ∃ c', W.C ci y'.2.2.1.step.val = some c' ∧ Follows W.p0 c c' ∧
      (c' ≠ c → y'.2.2.1.step.val = c'.pB.steps.val.length) := by
  obtain ⟨stp, hs, hn⟩ := nx
  obtain ⟨c0, hc0, -, hl, -⟩ := I.get _ _ hs
  rw [hc] at hc0
  obtain rfl := Option.some.inj hc0
  obtain ⟨c', hc', hf⟩ := hl (hn ▸ hnx)
  refine ⟨c', hn ▸ hc', hf, fun ne => ?_⟩
  rw [hn]
  exact (I.ent _ stp c hs hc).1 (hn ▸ hnx) c' hc' ne

/-! ## The offset over absorbed ops -/

section Offset

open BeamcProofs.Ssa (bind_eq_ok)

variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (Std.U32 × Std.U32)} {atoms : Slice String}

/-- A `FrameEnter` pushes a step: it is not absorbed. -/
theorem frameEnter_step {p p' : mach_verify.segprod.Prod} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {frame : Std.U32} {pos start : Std.Usize} {sp sp' : Std.I64} {on on' : alloc.vec.Vec Std.U32}
    {first prev first' prev' : Std.U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {o : mach_verify.segprod.Op}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameEnter frame) pos sp start on first prev sub =
      ok (.Ok o, p', ar', sp', on', first', prev', sub')) : ∃ kind ws, o = .Step kind ws := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  split at h
  · simp at h
  · split at h
    · simp at h
    split at h
    · simp at h
    · obtain ⟨f, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨sp1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨w, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨ws, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨saved, -, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨n, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ar1, ws1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
      exact ⟨_, _, e.1.symm⟩

/-- **An absorbed op keeps the stack offset**: a `FrameEnter` and a `FrameExit` push a step. -/
theorem goto_offset (c : Call mf sigs atoms) {q : Std.Usize} (hr : c.r = .Ok (.Goto q)) : c.sp' = c.sp := by
  have h := c.eq
  rw [hr] at h
  refine (SegprodTrace.call_offset c hr).2.2 (fun f hf => ?_) fun f hf => ?_
  · rw [hf] at h
    obtain ⟨_, _, e⟩ := frameEnter_step h
    cases e
  · rw [hf] at h
    obtain ⟨-, -, -, -, _, _, -, -, -, e⟩ := BeamcProofs.RouteB.E2.one_op_frameExit_paired h
    cases e

/-- **An absorbed run keeps the stack offset.** -/
theorem absorb_offset {p0 : mach_verify.segprod.Prod} {x y : SegprodTrace.Pt}
    (a : Absorb mf sigs atoms p0 x y) : y.2 = x.2 := by
  induction a with
  | refl _ => rfl
  | goto c hx hr _ _ _ _ ih =>
    subst hx
    exact ih.trans (goto_offset c hr)

/-- **A call is made where the frame is entered, or by a function that saves nothing**: `call_roots` places every
collecting call, one without a safepoint too (`collects_where_framed mf 0`). `noNone`: `check_segment` accepted
the step (`roots_ok_noNone`); `sv0`: no register is saved without a frame (`FrameCert.noSave0`). -/
theorem framed_of_roots {p : mach_verify.segprod.Prod} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {pos : Std.Usize} {d : Std.I64} {roots : alloc.vec.Vec opt_verify.seg.Loc} {saved : List Nat}
    (h : mach_verify.segprod.call_roots p mf ar pos d = ok (roots, ar'))
    (noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ roots.val)
    (sv0 : mf.frame_size = 0#u32 → saved = []) : d.val ≠ 0 ∨ saved = [] := by
  by_cases hf : mf.frame_size = 0#u32
  · exact .inr (sv0 hf)
  · exact .inl fun hd => BeamcProofs.RouteB.E2.call_roots_framed h noNone hf
      (IScalar.eq_of_val_eq (by simpa using hd))

end Offset

/-! ## The machine back from a call -/

section Back

variable {World : Type}

/-- **The machine is back from a call at op `p`**, from the state `σ` the walk stood at (over the absorbed
ops before the call): in the same function, SP and `ctx` kept; `entered` is not lost, and is as it was unless
the function's frame is entered (offset `d ≠ 0`) or it saves no register. -/
structure BackAtPc (X : CutCtx World) (σ σ' : BeamcProofs.Sim.MachEv.State World) (d : Std.I64) (p : Nat) :
    Prop where
  func : σ'.func = σ.func
  pc : σ'.m.pc = p
  sp : σ'.m.regs X.arch.spReg = σ.m.regs X.arch.spReg
  ctx : σ'.m.regs X.arch.ctxReg = σ.m.regs X.arch.ctxReg
  entered : σ.entered = true → σ'.entered = true
  fresh : d.val = 0 → σ.entered = false → σ'.entered = false ∨ X.prog.saved X.arch σ.func = []

/-- **A runtime row that resumes at the next op** is back at that op (`q` the call's op, reached over the
absorbed prefix, which moves the pc only). -/
theorem back_row {X : CutCtx World} {abi : Abi} {row : AbiRow} {sig} {σ σ' : BeamcProofs.Sim.MachEv.State World}
    {tr : Trace} {q : Nat} (d : Std.I64)
    (h : RowSat X.arch abi X.prog X.runtime sig row { σ with m := { σ.m with pc := q } } tr σ')
    (next : row.resumes = .next) : BackAtPc X σ σ' d (q + 1) := by
  unfold RowSat at h
  obtain ⟨hres, -, -, -, -, -, -, -, -, hctx, -⟩ := h
  rw [next] at hres
  obtain ⟨pc, func, -, ent, sp⟩ := hres
  exact ⟨func, pc, sp, hctx, fun e => ent.trans e, fun _ e => .inl (ent.trans e)⟩

/-- **A `CallBack`** (a compiled callee's run too) is back at the next op. `fr`: a call is made where the frame
is entered, or by a function that saves nothing (`segprod.rs` `collects_where_framed`). -/
theorem back_call {X : CutCtx World} {abi : Abi} {row : AbiRow} {σ σ' : BeamcProofs.Sim.MachEv.State World}
    {q : Nat} {d : Std.I64} (h : CallBack X.arch abi X.prog row { σ with m := { σ.m with pc := q } } σ')
    (fr : d.val ≠ 0 ∨ X.prog.saved X.arch σ.func = []) : BackAtPc X σ σ' d (q + 1) :=
  ⟨h.func, h.pc, h.sp, h.ctx, h.entered, fun d0 _ => .inr (fr.resolve_left fun hd => hd d0)⟩

/-- **A compiled callee's run** back at the next op, by its contract. -/
theorem back_callee {X : CutCtx World} {abi : Abi} {row : AbiRow} {σ σ1 σ' : BeamcProofs.Sim.MachEv.State World}
    {q n : Nat} {tr : Trace} {d : Std.I64}
    (ok : BeamcProofs.RouteB.Checker.CallContract.CalleeOk X.arch abi X.prog X.tbl X.runtime row
      { σ with m := { σ.m with pc := q } })
    (enter : MachEvStep X.arch abi X.prog X.tbl X.runtime { σ with m := { σ.m with pc := q } } [] σ1)
    (run : BeamcProofs.RouteB.Checker.CallContract.Within X.arch abi X.prog X.tbl X.runtime σ.frames.length n σ1
      tr σ')
    (back : BeamcProofs.RouteB.Checker.CallContract.BackAt { σ with m := { σ.m with pc := q } } σ')
    (fr : d.val ≠ 0 ∨ X.prog.saved X.arch σ.func = []) : BackAtPc X σ σ' d (q + 1) :=
  back_call (ok n tr σ1 σ' enter run back).1 fr

/-- **From the producer's link**: the event step's call `c` leaves the walk at `e`, at its own offset (`hs`: any
op but the frame ops), the machine is back there, and the next step is another call's. -/
theorem back_follows {X : CutCtx World} {W : SegCalls} {σt σt' : BeamcProofs.Sim.MachEv.State World}
    {c c' : Call W.mf W.sigs W.atoms} (hf : Follows W.p0 c c') (ne : c' ≠ c) {e : SegprodTrace.Pt}
    (he : c.exit = some e) (hs : e.2 = c.sp) (B : BackAtPc X σt σt' c.sp e.1) (d : Std.I64)
    (a : Absorb W.mf W.sigs W.atoms W.p0 (σt.m.pc, d) c.entry) :
    ∃ p, BackAtPc X σt σt' d p ∧ Absorb W.mf W.sigs W.atoms W.p0 (p, d) c'.entry ∧
      SegprodTrace.Stop W.mf W.p0 (p, d) c'.entry := by
  obtain rfl : c.sp = d := absorb_offset a
  obtain ⟨e', he', a'⟩ := hf.resolve_left fun h => ne h.symm
  rw [he] at he'
  obtain rfl := Option.some.inj he'
  exact ⟨e.1, B, hs ▸ a'⟩

/-- **`TgtPc` at the restart after a call**: the machine is back at `z`, from which the next step's call is
reached over absorbed ops. -/
theorem tgtPc_back {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {ci : Std.Usize}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {y y' : WState} (ht : TgtPc X W pin ci σt y)
    {c c' : Call W.mf W.sigs W.atoms} (hc : W.C ci y.2.2.1.step.val = some c)
    (hc' : W.C ci y'.2.2.1.step.val = some c')
    (spR : c.pB.ri.sp.val = X.arch.spReg) (ctxR : c.pB.ri.ctx.val = X.arch.ctxReg)
    (nEnd : ¬ EndOp c.op) (nT : ¬ TailRes W c) (nE : ¬ EdgeStep W c y.2.2.1.step.val)
    (first : TailRes W c' → y'.2.2.1.step.val = c'.pB.steps.val.length)
    (back : ∀ d, Absorb W.mf W.sigs W.atoms W.p0 (σt.m.pc, d) c.entry →
      ∃ p, BackAtPc X σt σt' d p ∧ Absorb W.mf W.sigs W.atoms W.p0 (p, d) c'.entry ∧
        SegprodTrace.Stop W.mf W.p0 (p, d) c'.entry) :
    TgtPc X W pin ci σt' y' := by
  obtain ⟨hf, hs, c0, d, hops, hinv, hc0, ha, hctx, hsp, hen, hun⟩ := ht
  rw [hc] at hc0
  obtain rfl := Option.some.inj hc0
  have ntail : ¬ TailAt W c σt d y := fun h => nT h.1
  have ha0 := (ha.resolve_right fun h => h.elim ntail fun e => nE e.1).1
  have hun0 := (hun.resolve_right fun h => h.elim nEnd ntail)
  obtain ⟨p, B, a', hst⟩ := back d ha0
  have hri := SegprodLand.riConst_of_inv hinv _ _ _ _ hc hc'
  refine ⟨B.func.trans hf, hs, c', d, hops, hinv, hc',
    .inl ⟨by rw [B.pc]; exact a', first, .inl (by rw [B.pc]; exact hst)⟩, ?_, ?_, hen.keep B.entered, .inl fun d0 => ?_⟩
  · rw [hri, ctxR, B.ctx, ← ctxR]; exact hctx
  · rw [hri, spR, B.sp, ← spR]; exact hsp
  · rcases hun0 d0 with e | e
    · have h := B.fresh d0 e
      rw [hf] at h
      exact h
    · exact .inr e

/-- **`TgtPc` back from a cold stub whose `back` is a cut**: the walk goes on at the `Jcc`'s own `End Edge`, with the
machine at that edge's `Label` (`at'`, EDGE-AT-PC: `edgeAt_back`). -/
theorem tgtPc_backEdge {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {ci : Std.Usize}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {y y' : WState} (ht : TgtPc X W pin ci σt y)
    {c : Call W.mf W.sigs W.atoms} (hc : W.C ci y.2.2.1.step.val = some c)
    (spR : c.pB.ri.sp.val = X.arch.spReg) (ctxR : c.pB.ri.ctx.val = X.arch.ctxReg)
    (nEnd : ¬ EndOp c.op) (nT : ¬ TailRes W c) (nE : ¬ EdgeStep W c y.2.2.1.step.val)
    (hc' : W.C ci y'.2.2.1.step.val = some c) (at' : EdgeAt W c σt' c.sp y') {p : Nat}
    (back : BackAtPc X σt σt' c.sp p) : TgtPc X W pin ci σt' y' := by
  obtain ⟨hf, hs, c0, d, hops, hinv, hc0, ha, hctx, hsp, hen, hun⟩ := ht
  rw [hc] at hc0
  obtain rfl := Option.some.inj hc0
  have ntail : ¬ TailAt W c σt d y := fun h => nT h.1
  have ha0 := (ha.resolve_right fun h => h.elim ntail fun e => nE e.1).1
  have hun0 := (hun.resolve_right fun h => h.elim nEnd ntail)
  obtain rfl : c.sp = d := absorb_offset ha0
  refine ⟨back.func.trans hf, hs, c, c.sp, hops, hinv, hc', .inr (.inr at'), ?_, ?_, hen.keep back.entered,
    .inl fun d0 => ?_⟩
  · rw [ctxR, back.ctx, ← ctxR]; exact hctx
  · rw [spR, back.sp, ← spR]; exact hsp
  · rcases hun0 d0 with e | e
    · have h := back.fresh d0 e
      rw [hf] at h
      exact h
    · exact .inr e

/-- **`TgtPc` after a tail resolver's `Barrier`**: the resolver returned and the failure check fell through;
the machine is at the call's `FrameExit` (`c.pos + 3`), the walk at the call's second step, its `Float`
(TAIL-BARRIER-FIRST). -/
theorem tgtPc_tailBarrier {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {ci : Std.Usize}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {y y' : WState} (ht : TgtPc X W pin ci σt y)
    {c : Call W.mf W.sigs W.atoms} (hc : W.C ci y.2.2.1.step.val = some c) (hT : TailRes W c)
    (spR : c.pB.ri.sp.val = X.arch.spReg) (ctxR : c.pB.ri.ctx.val = X.arch.ctxReg)
    (atB : y.2.2.1.step.val = c.pB.steps.val.length)
    (hc' : W.C ci y'.2.2.1.step.val = some c) (atF : y'.2.2.1.step.val = c.pB.steps.val.length + 1)
    (back : BackAtPc X σt σt' c.sp (c.pos.val + 3)) : TgtPc X W pin ci σt' y' := by
  obtain ⟨hf, hs, c0, d, hops, hinv, hc0, ha, hctx, hsp, hen, -⟩ := ht
  rw [hc] at hc0
  obtain rfl := Option.some.inj hc0
  have ntail : ¬ TailAt W c σt d y := by
    rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> omega
  have nedge : ¬ EdgeAt W c σt d y := by
    rintro ⟨⟨-, ⟨_, _, h⟩, -⟩, -⟩
    obtain ⟨-, _, _, _, _, -, h2, -⟩ := hT
    rw [h] at h2
    cases h2
  obtain rfl : c.sp = d := absorb_offset (ha.resolve_right fun h => h.elim ntail nedge).1
  have at' : TailAt W c σt' c.sp y' := ⟨hT, .inl ⟨atF, back.pc, rfl⟩⟩
  refine ⟨back.func.trans hf, hs, c, c.sp, hops, hinv, hc', .inr (.inl at'), ?_, ?_,
    hen.keep back.entered, .inr (.inr at')⟩
  · rw [ctxR, back.ctx, ← ctxR]; exact hctx
  · rw [spR, back.sp, ← spR]; exact hsp

end Back

end BeamcProofs.CertCheck.OpenTgt
